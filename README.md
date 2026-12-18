# verified-b64

Base64 (RFC 4648, standard alphabet, padded, strict decoding) in hand-written
AArch64 NEON, ARMv7-A NEON, x86-64 AVX2/SSSE3/scalar and i686 SSSE3/scalar
assembly, with machine-checked proofs in
Lean 4. Modeled on [Verified Garbage](https://verified-garbage.dev/): the
assembly is written as Lean data over small ISA models, the proofs are about
that data, and a printer emits the `.S` files. CI-style `make check-asm` fails
if the checked-in assembly differs from what Lean prints.

## What is proven

| Property | AArch64 (`vb64_*_neon`, `vb64_*_neon_dit`) | x86-64 (`vb64_*_avx2`, `vb64_*_ssse3`, `vb64_*_x64`) | ARMv7-A (`vb64_*_armv7_neon`) | i686 (`vb64_*_i686_ssse3`, `vb64_*_i686`) |
|---|---|---|---|---|
| Spec: `decode (encode x) = some x`, `decode y = some x → encode x = y`, decode injective | `SpecProofs.lean` | (same spec) | (same spec) | (same spec) |
| Functional correctness of encode | `encode_correct`, `encodeDit_correct` | `encodeAvx2_correct`, `encodeSsse3_correct`, `encodeScalar_correct` | `encodeArmv7_correct` | `encodeSsse3_correct`, `encodeScalar_correct` (`X86_32/EncodeMain.lean`) |
| Functional correctness of decode | `decode_correct`, `decodeDit_correct` | `decodeAvx2_correct`, `decodeSsse3_correct`, `decodeScalar_correct` | `decodeArmv7_correct` | `decodeSsse3_correct`, `decodeScalar_correct` (`X86_32/DecodeMain.lean`) |
| Per-instruction memory bounds | `encode_safe`, `decode_safe`, `encodeDit_safe`, `decodeDit_safe` | `*_safe` and `*_call_safe` for AVX2, SSSE3 and scalar | `encode_safe`, `decode_safe` | `*_safe` and `*_call_safe` for SSSE3 and scalar |
| Constant time (no secret-dependent branches or addresses) | `encode_ct`, `decode_ct`, `encodeDit_ct`, `decodeDit_ct` | `encodeAvx2_ct`, `decodeAvx2_ct`, `encodeSsse3_ct`, `decodeSsse3_ct`, `encodeScalar_ct`, `decodeScalar_ct` | `encodeArmv7_ct`, `decodeArmv7_ct` | `encodeSsse3_ct`, `decodeSsse3_ct`, `encodeScalar_ct`, `decodeScalar_ct` (`X86_32/Safety.lean`) |
| Callee-saved registers preserved (AAPCS64 x18–x30 and all of v8–v15; SysV rbx, rbp, rsp, r12–r15) | `encode_abi`, `decode_abi`, `encodeDit_abi`, `decodeDit_abi` | `*_abi` | `encodeArmv7_abi`, `decodeArmv7_abi` (AAPCS r4–r11, sp, lr, d8–d15) | `*_abi` (`X86_32/Abi.lean`: ebx, esi, edi, ebp, esp restored) |

**`encode_correct`** (`lean/VB64/Arm/EncodeMain.lean`): if the source and
destination do not wrap the address space and do not overlap, the encoder
terminates, returns `4⌈n/3⌉`, and leaves memory equal to the initial memory
with exactly `VB64.encode input` written at `dst`.

**`decode_correct`** (`lean/VB64/Arm/DecodeMain.lean`): under the same
conditions (with destination capacity `n/4*3`), the decoder terminates and
its final memory differs only within `dst[0, n/4*3)`. If `VB64.decode input = some out`, it
returns `out.length` and `out` is a prefix of what it wrote. If the input is
invalid (`none`), it returns −1. That covers bad length, bad characters,
misplaced padding, and non-zero bits under padding.

### Per-instruction memory safety

Each target's `Memory.lean` proves that every execution under the corresponding
functional preconditions is an `Isa.Checked` execution with the same result and
trace. `BlockOK` checks the state immediately before each instruction. Reads
must fit the input, writes must fit the full destination capacity and the
effective addresses and ends must not wrap. The checker also handles the
i686 stack and immutable tables. These bounds apply on malformed inputs too.

- `footprint_effect` connects each instruction's declared width and direction
  to `step`. Varying memory outside a load's window leaves its result unchanged.
  A store performs a `Mem.write` of the declared length. `footprint_leak`
  connects the address to the existing trace model.
- `Access.Model.verify_sound` checks straight-line blocks. The loop proofs track
  the remaining source, destination, count and stack depth. For instance, AVX2
  encode requires 52 readable bytes before consuming 48. The final four input
  characters stay available through the decode loops.
- `Access.Model.checked_terminates` combines `*_correct` and `*_safe` with a
  caller-supplied map of readable and writable bytes. It gives a terminating
  execution satisfying the original postcondition with each byte permission
  checked at the machine address.
- x86 `*_call_safe` also proves preservation of the saved return word.
  On x86-64, `ReturnSlot` requires eight nonwrapping bytes at entry RSP disjoint
  from the output. On i686 the existing frame conditions suffice.
  `ReturnSafe.ret_checked` models the final return separately and proves
  the read is permitted, the target word is unchanged and the post-return
  stack pointer advances by one word. Arm returns via a preserved link register.
- `Regression.lean` includes the one-past-end load and same-byte store that
  pass the functional, trace and register checks. It proves the checked
  execution rejects them. It also exercises a destination overlapping the
  return word, short vector windows, stack limits and size arithmetic.

The caller must provide stable, mapped buffers with the stated permissions,
a valid stack and a valid return target. The ISA models keep literal data
separate and check each load against its table length. Physical placement,
alignment, code and literal mappings, and translation to linked instructions
remain assumptions. Writable buffers and stack space must not alias code or
literal pools.

### Target details

**DIT on AArch64** (`lean/VB64/Arm/Dit.lean`) applies when the OS reports FEAT_DIT.
`vb64_encode` and `vb64_decode` then call `vb64_*_neon_dit`, which run the same
code with PSTATE.DIT (data-independent timing) on. Each reads DIT into x4,
turns it on if it was off, and turns it off again on return only if it was off
at entry. `encodeDit_dit` and `decodeDit_dit` prove three things. The function
body starts with DIT on. It never writes DIT (`encode_keepsDit`,
`decode_keepsDit`), so every instruction of encoding and decoding runs with
DIT on. On return DIT is what the caller had. `encodeDit_ct` and
`decodeDit_ct` show the trace depends only on x0..x2 and on the caller's DIT
setting. Dispatch probes `hw.optional.arm.FEAT_DIT` on macOS and `HWCAP_DIT`
on Linux. Other systems and failed probes use plain NEON. After enabling
DIT the printer emits `dsb nsh` and `isb`. The DIT proof covers the state bit.
Speculation and hardware timing remain outside the model.

The x86-64 theorems (`lean/VB64/X86/EncodeMain.lean`, `DecodeMain.lean`,
`Avx.lean`, `DecodeAvx.lean`) state the same properties for the SysV registers
(`rdi` = dst, `rsi` = src, `rdx` = n, result in `rax`), for the AVX2, SSSE3 and
scalar functions. The AVX2 functions run 256-bit blocks (48 bytes in per
encode iteration, 32 per decode iteration), then `vzeroupper`, then hand the
rest to the SSSE3 loop and the scalar tail. The model gives each vector
register an upper 128-bit half; legacy SSE instructions leave it alone, and
the VEX instructions used (all in-lane) apply the SSE lane function to both
halves. The proofs reuse the SSSE3 lemmas on each half.

The ARMv7-A theorems (`lean/VB64/Arm32/EncodeMain.lean`, `DecodeMain.lean`,
`Safety.lean`) state the same properties for `vb64_encode_armv7_neon` and
`vb64_decode_armv7_neon` (A32, AAPCS hard-float, `r0` = dst, `r1` = src,
`r2` = n, result in `r0`) over a 32-bit address space: `encodeArmv7_correct`,
`decodeArmv7_correct`, `encodeArmv7_ct`, `decodeArmv7_ct`, and
`encodeArmv7_abi`, `decodeArmv7_abi` (r4–r11, sp, lr and d8–d15 preserved;
return is `bx lr`). The functions write only r0–r3, r12, d0–d7 and d16–d31 and
use no stack. NEON is assumed: `src/dispatch.c` does not check for it on
32-bit Arm.

The i686 theorems (`lean/VB64/X86_32/`, namespace `VB64.X86_32`) are about
`vb64_encode_i686_ssse3`, `vb64_decode_i686_ssse3`, `vb64_encode_i686` and
`vb64_decode_i686`, which take `dst, src, n` on the stack (cdecl / System V
i386) and return in `eax`. These functions save the callee-saved registers on the stack and pop them
back, so the theorems differ from the x86-64 ones in three ways. The
correctness theorems also require that neither buffer overlaps the
function's stack frame `[esp − F, esp + 16)`, where F is 160 bytes for SSSE3
encode, 144 for SSSE3 decode and 16 for the scalar functions. Their
postcondition lets the F bytes below esp change as well as `dst`. The ABI
theorems hold under the same preconditions, since a write through `dst` into
the frame would corrupt the saved registers. Constant time is stated for two
runs with the same esp and the same three argument words.

i686 has no RIP-relative addressing, so the SSSE3 functions are made
position-independent by building their constant tables on the stack with
`push imm32` and loading them with `movdqu` relative to esp. They need no GOT,
no relocations and no call/pop thunk.

**Constant time** is noninterference over a trace of observations (branch
outcomes and memory addresses): two runs that agree on the public registers
(`dst`, `src`, `n`) produce identical traces, whatever the input bytes. Table
lookups are in-register (`tbl`/`tbx`, `vtbl`/`vtbx`, `pshufb`), never secret-indexed loads.
The decoder's return value is computed branch-free in an epilogue after the
last observation. This trace guarantee applies to the modeled routines.
The Go decoder branches on validity. The Python decoder also handles padding
length and raises exceptions.

`#print axioms` on each of these theorems reports only `propext`, `Classical.choice`,
`Quot.sound`, plus the `bv_decide` axioms described below. There is no `sorry`.

## Trusted computing base

You must trust the following. Everything else is checked by Lean.

- `lean/VB64/Spec.lean`: the RFC 4648 specification itself.
- `lean/VB64/Access.lean` and `Effects.lean` define the checked semantics,
  permitted regions and relation between the ISA and its memory footprints.
- `lean/VB64/Machine.lean` (`Exec`, `Terminates`, the trace semantics), `Mem.lean`,
  and the ISA models `Arm/Isa.lean` and `X86/Isa.lean`: these must match what
  the hardware does for the instructions used.
- For i686, the 32-bit model `X86_32/Isa.lean` and `X86_32/Mem.lean`.
- The printers in the ISA files and `lean/Emit.lean`, and the system assembler.
- The Lean 4 kernel and compiler. `bv_decide` proofs are checked by a compiled
  LRAT checker (they show up as `_native.bv_decide.ax_*` axioms), so the Lean
  compiler is trusted as it is for `native_decide`.
- `src/dispatch.c` (CPU feature dispatch: AVX2 needs CPUID and an XGETBV check
  that the OS saves YMM state) and the Go and Python bindings are
  tested, not proven.
- For ARMv7: `lean/VB64/Arm32/Isa.lean` and `Arm32/Mem.lean` (32-bit memory),
  on the same terms as the other ISA models, and the AAPCS.

Assumptions outside the model: the platform ABI (AAPCS64 / System V AMD64),
data-independent timing of the instructions used (on AArch64 with FEAT_DIT the
library turns DIT on itself; the model of `mrs`/`msr DIT` is trusted like the
rest of `Arm/Isa.lean`), and no speculative-execution side channels (Spectre is not
modeled).

## Layout

```
lean/VB64/Spec.lean, SpecProofs.lean   spec and round-trip theorems
lean/VB64/SpecBlocks.lean              index-wise spec lemmas used by the code proofs
lean/VB64/DecodeShared.lean            ISA-independent decode lemmas (sextet packing, the final quad)
lean/VB64/Machine.lean                 programs, trace semantics, proof rules, CT noninterference
lean/VB64/{Access,AccessRules,Effects}.lean    checked execution, bounds, memory effects
lean/VB64/{Arm,Arm32,X86,X86_32}/Memory.lean   per-instruction proofs
lean/VB64/Regression.lean              negative controls and arithmetic bounds
lean/VB64/Arm/{Isa,Code}.lean          AArch64 model and the two NEON functions
lean/VB64/Arm/Safety.lean              constant time and ABI
lean/VB64/Arm/Encode*.lean             encode correctness
lean/VB64/Arm/Decode*.lean             decode correctness
lean/VB64/Arm/Dit.lean                 the DIT entry points: correctness, DIT on and restored, CT, ABI
lean/VB64/X86/{Isa,Code,Safety}.lean   x86-64 model, AVX2, SSSE3 and scalar functions, CT and ABI
lean/VB64/X86/{Lemmas,Vec}.lean        x86-64 step lemmas and SSE lane functions
lean/VB64/X86/Encode*.lean             x86-64 encode correctness
lean/VB64/X86/Decode*.lean             x86-64 decode correctness
lean/VB64/X86/Avx.lean                 AVX2 encode correctness and 256-bit helpers
lean/VB64/X86_32/{Mem,Isa,Code}.lean   i686 model and the four functions
lean/VB64/X86_32/{Safety,Frame,Wrap,Abi}.lean   i686 CT, stack frame and ABI
lean/VB64/X86_32/{Encode,Decode}*.lean          i686 correctness
asm/i686.S                             i686 assembly, printed by lean/Emit.lean
lean/Emit.lean                         prints all four assembly files
lean/VB64/Arm32/{Mem,Isa,Code}.lean    ARMv7-A model (32-bit memory) and the two NEON functions; printed to asm/armv7.S
lean/VB64/Arm32/Safety.lean            ARMv7 constant time and ABI
lean/VB64/Arm32/{Lemmas,MemLemmas}.lean  ARMv7 step and memory lemmas
lean/VB64/Arm32/Encode*.lean, Decode*.lean  ARMv7 encode and decode correctness
include/vb64.h, src/dispatch.c         C API and runtime dispatch
go/                                    Go package (cgo wrapper, tests, benchmarks)
python/                                Python package (CPython extension, tests)
tests/, bench/                         differential tests and throughput benchmark
```

## Building

Requires Lean via `elan` (the toolchain is pinned in `lean/lean-toolchain`) and a C compiler
with C11 atomics. All targets require little-endian byte order.

```bash
make proofs        # check all proofs
make check-asm     # rebuild the asm from Lean and diff against asm/
make test          # native tests, concurrent first use and assembly checks
make test-tsan     # repeat cold dispatch with ThreadSanitizer where supported
make test ARCH=x86_64          # on Apple silicon, runs under Rosetta
VB64_FORCE_SCALAR=1 build/x86_64/test
ROSETTA_ADVERTISE_AVX=1 build/x86_64/test   # Rosetta runs AVX2 but hides it from CPUID without this
VB64_FORCE_SSSE3=1 build/x86_64/test       # cap dispatch at SSSE3
make test ARCH=armv7           # arm-linux-gnueabihf-gcc; runs under qemu-arm unless the host is ARMv7
make test ARCH=i686            # i686-linux-gnu-gcc; runs under qemu-i386 unless the host is i686
VB64_FORCE_SCALAR=1 qemu-i386 -L /usr/i686-linux-gnu build/i686/test
make bench
make shared        # build/<arch>/libvb64.{so,dylib}, for ctypes, Java FFM, etc.
make go-test       # Go wrapper tests against encoding/base64; also ARCH=x86_64, armv7, i686 (under qemu)
make py-test       # Python extension tests against base64/binascii; PYTHON=... to pick an interpreter
```

The tests cover the RFC vectors, invalid inputs, 20,000 random round trips
and corruptions against a reference implementation, guard-page bounds checks,
and every byte value substituted at each position in two eight-byte inputs.

## C buffer sizes

Use `vb64_encoded_len(n)` or `VB64_ENCODED_LEN(n)` for a `size_t` length.
Both return `SIZE_MAX` if the result would overflow. Check for this sentinel
before allocating. `vb64_encode_checked(dst, capacity, src, n)` returns the
same sentinel before touching either buffer on overflow or short capacity.
The original `vb64_encode` rejects overflow but relies on the caller for capacity.

Reserve `VB64_DECODE_CAPACITY(n)` bytes even on padded inputs. For example,
`Zg==` needs three writable bytes and returns one. Discard the destination
on failure and use only the returned prefix on success. Keep the source
stable and disjoint from the destination throughout either operation.

## Go

The `go/` package links the static library through cgo, so run `make` (or
`make ARCH=x86_64` for amd64, `ARCH=armv7` for arm, `ARCH=i686` for 386) before `go build`. It exposes `Encode`,
`EncodeToString`, `Decode`, `DecodeString` and `Impl`. The decoder is strict:
unlike `encoding/base64` it rejects `\r` and `\n`, and it agrees with
`base64.StdEncoding.Strict()` on everything else. The wrapper is trusted, not
proven. It checks buffer sizes and overlap before calling into C. `EncodedLen`
panics on a negative length or if the encoded size exceeds `math.MaxInt`.

Each cgo call costs tens of nanoseconds, so on an M5 Pro the stdlib is faster
for tiny inputs (16 bytes: 0.69 vs 2.6 GB/s encode). vb64 is faster from about
256 bytes up. At 1 MiB it runs 22.5 GB/s encode and 16.3 GB/s decode, against
3.5 and 4.8 GB/s for the stdlib (`go test -bench .` in `go/`).

## Python

`python/` is a CPython extension (Python 3.9 and later) with `vb64.encode`,
`vb64.decode`, `vb64.impl` and `vb64.Error`, a subclass of `binascii.Error`.
`pip install ./python` compiles the extension together with `src/dispatch.c`
and the assembly for the host. `make py-test` builds it in place without
setuptools and runs the tests. `decode` accepts bytes-like objects and ASCII
`str`, and rejects whitespace, which `base64.b64decode` skips by default.
At 64 KiB and above the extension releases the GIL for exact `bytes` inputs
and for ASCII strings on decode. It keeps the GIL for other buffers, including
read-only views with potentially writable aliases. Keep the storage stable for
the whole call. Synchronize native writers or use an immutable copy. The
extension requires the GIL and no longer opts into free-threaded execution.
The Python decoder branches on validity and output length.

On an M5 Pro, vb64 encodes 16 bytes in 27 ns against 48 ns for
`binascii.b2a_base64`, and it is faster at every size measured.
From 64 KiB it runs about 24.5 GB/s encode and 17.2 GB/s decode, against 4.6
and 6.0 GB/s for `binascii`.

## Performance

Input throughput in GB/s on an Apple M5 Pro, against a straightforward table-driven
C reference (`tests/ref.h`):

| bytes | encode NEON | encode ref | decode NEON | decode ref |
|---:|---:|---:|---:|---:|
| 16 | 5.8 | 4.3 | 0.66 | 0.51 |
| 64 | 14.4 | 4.4 | 2.3 | 0.45 |
| 256 | 20.6 | 4.2 | 6.6 | 0.41 |
| 4 KiB | 24.3 | 4.3 | 15.7 | 0.37 |
| 1 MiB | 24.5 | 4.4 | 17.1 | 0.38 |

On x86-64 (Intel Xeon Platinum 8375C, Ice Lake, 2.9 GHz; GB/s of input):

| bytes | encode AVX2 | encode SSSE3 | decode AVX2 | decode SSSE3 |
|---:|---:|---:|---:|---:|
| 256 | 3.7 | 3.0 | 4.7 | 4.2 |
| 4 KiB | 12.6 | 7.7 | 12.1 | 8.8 |
| 64 KiB | 14.8 | 8.6 | 13.4 | 9.4 |
| 1 MiB | 12.8 | 8.6 | 13.2 | 9.4 |

Dispatch picks AVX2 where the CPU and OS support it. Under Rosetta 2 the
AVX2 path is slower than SSSE3, so Rosetta numbers say nothing about native
chips.

The NEON table above is for the functions without DIT, or for a caller that
already runs with DIT on. DIT itself costs nothing on the M5 Pro, but each
write to it costs about 9 ns. When the caller has DIT off, `vb64_*_neon_dit`
writes it twice per call, about 25 ns in all:

| bytes | encode, DIT off at entry | encode, DIT on at entry | decode, DIT off at entry | decode, DIT on at entry |
|---:|---:|---:|---:|---:|
| 16 | 0.57 | 5.8 | 0.41 | 0.65 |
| 64 | 2.2 | 14.4 | 1.5 | 2.3 |
| 256 | 7.1 | 20.9 | 4.9 | 7.0 |
| 1 KiB | 14.8 | 23.6 | 10.6 | 12.9 |
| 4 KiB | 21.3 | 24.5 | 14.9 | 15.9 |
| 1 MiB | 24.7 | 23.8 | 17.2 | 17.0 |

Code that makes many short calls can turn DIT on once around the whole batch
(`msr DIT, #1`, or `crypto/subtle.WithDataIndependentTiming` in Go 1.24+). The
library then skips the DIT writes and the enable barrier.

On AArch64, input that does not fill a 48-byte NEON block goes 12 bytes at a
time through a table-shuffle path (`encVec12`), and the last group or two reuse
the same vector code on a single lane, so encoding beats the reference at every
size. Short inputs on the other architectures still go through a scalar loop.

## Future work

- The same small-input path for decode, and for encode on x86-64, ARMv7 and i686.
