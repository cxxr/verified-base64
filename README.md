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

### i686

The 32-bit functions `vb64_encode_i686_ssse3`, `vb64_decode_i686_ssse3`,
`vb64_encode_i686` and `vb64_decode_i686` (`lean/VB64/X86_32/`) take
`dst, src, n` on the stack (cdecl / System V i386) and return in `eax`. The
same properties are proven:

| Property | i686 |
|---|---|
| Functional correctness of encode | `encodeSsse3_correct`, `encodeScalar_correct` (`X86_32/EncodeMain.lean`) |
| Functional correctness of decode | `decodeSsse3_correct`, `decodeScalar_correct` (`X86_32/DecodeMain.lean`) |
| Constant time | `encodeSsse3_ct`, `decodeSsse3_ct`, `encodeScalar_ct`, `decodeScalar_ct` (`X86_32/Safety.lean`) |
| ebx, esi, edi, ebp, esp restored | `*_abi` (`X86_32/Abi.lean`) |

These functions save the callee-saved registers on the stack and pop them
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
- For i686, the 32-bit model `X86_32/Isa.lean` and `X86_32/Mem.lean`.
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
lean/VB64/X86_32/{Mem,Isa,Code}.lean   i686 model and the four functions
lean/VB64/X86_32/{Safety,Frame,Wrap,Abi}.lean   i686 CT, stack frame and ABI
lean/VB64/X86_32/{Encode,Decode}*.lean          i686 correctness
asm/i686.S                             i686 assembly, printed by lean/Emit.lean
lean/Emit.lean                         prints asm/aarch64.S and asm/x86_64.S
include/vb64.h, src/dispatch.c         C API and runtime dispatch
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
make test ARCH=i686            # i686-linux-gnu-gcc; runs under qemu-i386 unless the host is i686
VB64_FORCE_SCALAR=1 qemu-i386 -L /usr/i686-linux-gnu build/i686/test
make bench
```

The tests cover the RFC vectors, invalid inputs, 20,000 random round trips
and corruptions against a reference implementation, guard-page bounds checks,
and every final-quad character combination.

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
