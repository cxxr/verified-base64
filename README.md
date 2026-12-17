# verified-b64

Base64 (RFC 4648, standard alphabet, padded, strict decoding) in hand-written
AArch64 NEON and x86-64 SSSE3/scalar assembly, with machine-checked proofs in
Lean 4. Modeled on [Verified Garbage](https://verified-garbage.dev/): the
assembly is written as Lean data over small ISA models, the proofs are about
that data, and a printer emits the `.S` files. CI-style `make check-asm` fails
if the checked-in assembly differs from what Lean prints.

## What is proven

| Property | AArch64 (`vb64_*_neon`) | x86-64 (`vb64_*_ssse3`, `vb64_*_x64`) |
|---|---|---|
| Spec: `decode (encode x) = some x`, `decode y = some x → encode x = y`, decode injective | `SpecProofs.lean` | (same spec) |
| Functional correctness of encode | `encode_correct` | `encodeSsse3_correct`, `encodeScalar_correct` |
| Functional correctness of decode | `decode_correct` | `decodeSsse3_correct`, `decodeScalar_correct` |
| Constant time (no secret-dependent branches or addresses) | `encode_ct`, `decode_ct` | `encodeSsse3_ct`, `decodeSsse3_ct`, `encodeScalar_ct`, `decodeScalar_ct` |
| Callee-saved registers preserved (AAPCS64 x18–x30 and all of v8–v15; SysV rbx, rbp, rsp, r12–r15) | `encode_abi`, `decode_abi` | `*_abi` |

**`encode_correct`** (`lean/VB64/Arm/EncodeMain.lean`): if the source and
destination do not wrap the address space and do not overlap, the encoder
terminates, returns `4⌈n/3⌉`, and leaves memory equal to the initial memory
with exactly `VB64.encode input` written at `dst`.

**`decode_correct`** (`lean/VB64/Arm/DecodeMain.lean`): under the same
conditions (with destination capacity `n/4*3`), the decoder terminates and
writes only within `dst[0, n/4*3)`. If `VB64.decode input = some out`, it
returns `out.length` and `out` is a prefix of what it wrote. If the input is
invalid (`none`), it returns −1. That covers bad length, bad characters,
misplaced padding, and non-zero bits under padding.

The x86-64 theorems (`lean/VB64/X86/EncodeMain.lean`, `DecodeMain.lean`) state
the same properties for the SysV registers (`rdi` = dst, `rsi` = src, `rdx` = n,
result in `rax`), for both the SSSE3 and the scalar functions.

**Constant time** is noninterference over a trace of observations (branch
outcomes and memory addresses): two runs that agree on the public registers
(`dst`, `src`, `n`) produce identical traces, whatever the input bytes. Table
lookups are in-register (`tbl`/`tbx`, `pshufb`), never secret-indexed loads.
The decoder's return value is computed branch-free in an epilogue after the
last observation.

`#print axioms` on each of these theorems reports only `propext`, `Classical.choice`,
`Quot.sound`, plus the `bv_decide` axioms described below. There is no `sorry`.

## Trusted computing base

You must trust the following. Everything else is checked by Lean.

- `lean/VB64/Spec.lean`: the RFC 4648 specification itself.
- `lean/VB64/Machine.lean` (`Exec`, `Terminates`, the trace semantics), `Mem.lean`,
  and the ISA models `Arm/Isa.lean` and `X86/Isa.lean`: these must match what
  the hardware does for the instructions used.
- The printers in the ISA files and `lean/Emit.lean`, and the system assembler.
- The Lean 4 kernel and compiler. `bv_decide` proofs are checked by a compiled
  LRAT checker (they show up as `_native.bv_decide.ax_*` axioms), so the Lean
  compiler is trusted as it is for `native_decide`.
- `src/dispatch.c` (CPU feature dispatch) is tested, not proven.

Assumptions outside the model: the platform ABI (AAPCS64 / System V AMD64),
data-independent timing of the instructions used (on Arm, enable DIT for a hard
guarantee), and no speculative-execution side channels (Spectre is not
modeled).

## Layout

```
lean/VB64/Spec.lean, SpecProofs.lean   spec and round-trip theorems
lean/VB64/SpecBlocks.lean              index-wise spec lemmas used by the code proofs
lean/VB64/Machine.lean                 programs, trace semantics, proof rules, CT noninterference
lean/VB64/Arm/{Isa,Code}.lean          AArch64 model and the two NEON functions
lean/VB64/Arm/Safety.lean              constant time and ABI
lean/VB64/Arm/Encode*.lean             encode correctness
lean/VB64/Arm/Decode*.lean             decode correctness
lean/VB64/X86/{Isa,Code,Safety}.lean   x86-64 model, SSSE3 and scalar functions, CT and ABI
lean/VB64/X86/{Lemmas,Vec}.lean        x86-64 step lemmas and SSE lane functions
lean/VB64/X86/Encode*.lean             x86-64 encode correctness
lean/VB64/X86/Decode*.lean             x86-64 decode correctness
lean/Emit.lean                         prints asm/aarch64.S and asm/x86_64.S
include/vb64.h, src/dispatch.c         C API and runtime dispatch
go/                                    Go package (cgo wrapper, tests, benchmarks)
tests/, bench/                         differential tests and throughput benchmark
```

## Building

Requires Lean via `elan` (the toolchain is pinned in `lean/lean-toolchain`) and a C compiler.

```bash
make proofs        # check all proofs
make check-asm     # rebuild the asm from Lean and diff against asm/
make test          # native architecture
make test ARCH=x86_64          # on Apple silicon, runs under Rosetta
VB64_FORCE_SCALAR=1 build/x86_64/test
make bench
make shared        # build/<arch>/libvb64.{so,dylib}, for ctypes, Java FFM, etc.
make go-test       # Go wrapper tests against encoding/base64; also ARCH=x86_64
```

The tests cover the RFC vectors, invalid inputs, 20,000 random round trips
and corruptions against a reference implementation, guard-page bounds checks,
and every final-quad character combination.

## Go

The `go/` package links the static library through cgo, so run `make` (or
`make ARCH=x86_64` for amd64) before `go build`. It exposes `Encode`,
`EncodeToString`, `Decode`, `DecodeString` and `Impl`. The decoder is strict:
unlike `encoding/base64` it rejects `\r` and `\n`, and it agrees with
`base64.StdEncoding.Strict()` on everything else. The wrapper is trusted, not
proven. It checks buffer sizes and overlap before calling into C.

Each cgo call costs tens of nanoseconds, so on an M5 Pro the stdlib is faster
for tiny inputs (16 bytes: 0.45 vs 2.7 GB/s encode). vb64 is faster from about
256 bytes up. At 1 MiB it runs 22.5 GB/s encode and 16.3 GB/s decode, against
3.5 and 4.8 GB/s for the stdlib (`go test -bench .` in `go/`).

## Performance

Input throughput in GB/s on an Apple M5 Pro, against a straightforward table-driven
C reference (`tests/ref.h`):

| bytes | encode NEON | encode ref | decode NEON | decode ref |
|---:|---:|---:|---:|---:|
| 256 | 10.9 | 4.1 | 6.8 | 0.43 |
| 4 KiB | 23.9 | 4.5 | 16.0 | 0.40 |
| 1 MiB | 24.6 | 4.4 | 17.3 | 0.38 |

The x86-64 SSSE3 path reaches about 9.7 GB/s encode and 7.7 GB/s decode at
1 MiB, measured under Rosetta 2. Encoding inputs under ~100 bytes is slower
than the reference, because they mostly go through the scalar loop. Decoding is
faster than the reference at every size measured.

## Future work

- An AVX2 path, which Rosetta could not run on the development machine.
- A faster small-input path.
