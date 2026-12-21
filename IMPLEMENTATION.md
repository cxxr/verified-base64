# Implementation guide

[Quick start](README.md) · [Source map](#source-map) · [Buffer contract](#buffer-contract) · [Proofs](#reading-the-proofs) · [Targets](#target-guide) · [Trust boundary](#trust-boundary) · [Tests](#building-and-testing) · [Performance](#performance)

**Edit the instructions in Lean.** Each target's `Code.lean` describes its
routines as lists of instructions joined by branches and loops. Lean checks
proofs about those programs. [Emit.lean](lean/Emit.lean) passes the same
programs to the target printers to produce the files in [asm/](asm/): one per
CPU target and one with WebAssembly modules.
This design follows [Verified Garbage](https://verified-garbage.dev/).

The native build and Python packaging consume the checked-in assembly
directly. Go compiles only what is inside its package, so [go/](go/) holds
copies of the header, dispatch and assembly, and [js/](js/) a copy of the
WebAssembly modules. `make asm` refreshes them. `make check-go` and
`make check-js` compare them. If you edit a program and run only `make test`,
you may still be testing the old assembly.

## Source map

| Change | Start here | Check alongside it |
| --- | --- | --- |
| Alphabet, padding or decoding rules | [Spec.lean](lean/VB64/Spec.lean) | [Alphabet.lean](lean/VB64/Alphabet.lean), [SpecProofs.lean](lean/VB64/SpecProofs.lean), [SpecBlocks.lean](lean/VB64/SpecBlocks.lean), [DecodeShared.lean](lean/VB64/DecodeShared.lean) |
| Instruction sequence or loop guard | Target `Code.lean` in the [target guide](#target-guide) | `EncodeMain.lean`, `DecodeMain.lean`, `Memory.lean` and `Safety.lean` |
| New instruction or addressing mode | Target `Isa.lean` | `step`, `leak`, printer, register effects, memory footprint and [Encodable.lean](lean/VB64/Encodable.lean) |
| Execution or observation semantics | [Machine.lean](lean/VB64/Machine.lean) | [Access.lean](lean/VB64/Access.lean), [AccessRules.lean](lean/VB64/AccessRules.lean), [Effects.lean](lean/VB64/Effects.lean) |
| Exported symbol or CPU selection | [Routines.lean](lean/VB64/Routines.lean), [Emit.lean](lean/Emit.lean), [dispatch.c](src/dispatch.c) | [C header](include/vb64.h), [Makefile](Makefile), [Python build](setup.py), `make sync-go` |
| Language binding | [Go](go/vb64.go), [CPython](python/vb64/_vb64.c), [Java](java/src/main/java/me/seancassidy/vb64), [TypeScript](js/src/index.ts) | [Go tests](go/vb64_test.go), [Python tests](python/tests/test_vb64.py), [Java tests](java/src/test/java/me/seancassidy/vb64/VerifiedBase64Test.java), [TypeScript tests](js/test/index.test.ts) |

### Changing a routine

1. Locate the symbol in [Routines.lean](lean/VB64/Routines.lean). Follow its
   program into the target's `Code.lean`. For a new instruction, define its
   effects and printed spelling together in `Isa.lean`.
2. Update the block proofs in `EncodeProof.lean`, `DecodeProof.lean`,
   `DecodeLast.lean` or `DecodeRaw.lean`, then the loop invariants in the
   corresponding `*Main.lean`.
   Check the [access widths](#loop-boundaries), trace and saved registers
   even when the result bytes stay the same.
3. Add a failing case to [Regression.lean](lean/VB64/Regression.lean) for a
   proof gap or to the runtime suite for a behavior change. Import new proof
   modules in [VB64.lean](lean/VB64.lean) so the default build checks them.
   [Audit.lean](lean/VB64/Audit.lean) lists the theorems that each routine needs.
4. Run `make asm` to rebuild the proofs, regenerate all outputs and copy them
   into `go/` and `js/`. Review `git diff -- asm/` and include the generated
   changes with the Lean edits. Run `make check-asm`, then the [tests for each affected target](#building-and-testing).

For a quick edit cycle, build an individual module from `lean/`, for example
`lake build VB64.X86.Memory`. To review an existing checkout for assembly
drift, run `make check-asm` **before** `make asm`. The former emits into
`build/asm-check/` for comparison. The latter overwrites `asm/`.

## Buffer contract

The [C API](include/vb64.h) takes lengths in bytes. Keep the source stable
and readable and the destination writable for its full capacity. The ranges
must be disjoint. The Lean preconditions require each exclusive end to be
strictly below the address-space limit.

| Operation on `n` input bytes | Space to reserve | Return value |
| --- | --- | --- |
| `vb64_encode_checked(dst, capacity, src, n)` | `vb64_encoded_len(n)` | Bytes written, or `SIZE_MAX` on overflow or short capacity |
| `vb64_encode(dst, src, n)` | Same, supplied by the caller | Bytes written, or `SIZE_MAX` on overflow |
| `vb64_decode(dst, src, n)` | `VB64_DECODE_CAPACITY(n)` | Decoded length, or `-1` on invalid input |
| `vb64url_encode`, `vb64url_encode_checked` | `vb64url_encoded_len(n)` | As above |
| `vb64url_decode(dst, src, n)` | `vb64url_decoded_len(n)` | As above |

**Encode.** The result takes `4 × ceil(n / 3)` bytes with no terminating NUL.
Check `vb64_encoded_len` or `VB64_ENCODED_LEN` for `SIZE_MAX` before allocating.
Both compute in `size_t` even for a narrow argument. Inputs above
`(SIZE_MAX / 4) * 3` fail before `n + 2` can overflow. A `uint32_t` input
length of `0xc0000001` needs 4,294,967,300 output bytes on a 64-bit host.
[The sizing test](tests/test.c) catches the old four-byte result.
The checked entry point rejects short capacity before touching either buffer.

**Decode.** Reserve `3 × floor(n / 4)` bytes. The final group may write three
bytes before accounting for padding. For example, `Zg==` requires three
writable bytes and returns one. Use only the returned prefix on success.
Discard the destination on failure. The disjoint, nonwrapping ranges imply
that the capacity fits a signed `ptrdiff_t` on every target (see `cap_bound`
in [Regression.lean](lean/VB64/Regression.lean)).

**Base64url.** The `vb64url_*` functions use `-` and `_` in place of `+` and
`/`, and no padding. Both capacities are exact: encoding `n` bytes writes
`ceil(4n / 3)` characters, and decoding never writes past the length that
valid input would produce. Input with `=`, `+` or `/` is rejected.

### Bindings

- **[Java](java/README.md)** calls the shared library through the foreign
  function API of Java 22. Arrays are passed in place, without a copy. Invalid
  input throws `IllegalArgumentException`. The jar holds one library per
  platform and loads it from a temporary directory.
- **[TypeScript](js/README.md)** runs the [WebAssembly](#webassembly) modules.
  The wrapper copies data in and out of module memory and clears it afterwards.
- **[Go](go/vb64.go)** uses cgo. `Encode` and `Decode` check slice lengths
  and overlap. `EncodedLen` panics for negative inputs or results larger
  than `math.MaxInt`. `DecodedLenMax` gives the full decode capacity.
  `EncodeToString` and `DecodeString` allocate their results. Invalid input
  returns `ErrInvalid`, including CR and LF, which Go's standard decoder skips.
  `EncodeURL` gives the same text as `base64.RawURLEncoding`. `DecodeURL`
  accepts only that text. `RawURLEncoding` itself also accepts nonzero trailing
  bits and line breaks.
- **[Python](python/README.md)** accepts contiguous bytes-like buffers and,
  on decode, ASCII strings. Invalid Base64 raises `vb64.Error`, a subclass of
  `binascii.Error`. `encode_url` and `decode_url` handle base64url. At 64 KiB or
  more, the extension releases the GIL only for exact `bytes` objects and ASCII
  strings on decode. A read-only view can still have a writable alias. The
  extension requires the GIL. Synchronize native writers separately or pass an
  immutable copy.

## Reading the proofs

### Specification and results

[Spec.lean](lean/VB64/Spec.lean) defines strict RFC 4648 Base64. The alphabet
and the padding are independent choices. `Alphabet` is `std` or `url`, and
`encodeRaw` and `decodeRaw` are `encode` and `decode` without padding. All of
them reject malformed length, invalid characters and nonzero discarded bits.
[SpecProofs.lean](lean/VB64/SpecProofs.lean) proves both directions.

- `decode_encode` gives `decode (encode x) = some x` for every byte string.
- `encode_decode` gives `decode y = some x → encode x = y`. Consequently,
  `decode_injective` rules out two distinct accepted encodings of the same bytes.
- `decodeRaw_encodeRaw`, `encodeRaw_decodeRaw` and `decodeRaw_injective` say the
  same without padding.

[Rfc.lean](lean/VB64/Rfc.lean) defines the encoding a second time, as a list of
bits cut into groups of six, and proves that the two definitions agree. It also
checks the RFC's test vectors.

The programs and theorems take the alphabet as an instance argument, so each
routine is proven for all four combinations.
[Routines.lean](lean/VB64/Routines.lean) names the two that are printed:
standard with padding as `vb64_*`, and URL-safe without as `vb64url_*`.

[Machine.lean](lean/VB64/Machine.lean) defines `Isa.Exec p s u t` for a
program `p` that starts in `s`, ends in `u` and produces observation trace `t`.
`Terminates` adds existence of an execution satisfying a postcondition.

Under `EncPre` or `DecPre` (the framed `EncPre32` or `DecPre32` on i686),
`*_correct` proves termination and the following results.

- Encoding returns the exact length. Final memory equals the initial memory
  with the specified encoding written at the destination.
- Decoding writes a bounded sequence. On success the specified output is a
  prefix of that sequence and the return register holds its length. On error
  the register contains all ones. Both outcomes satisfy the same size bound.
- On i686 the final memory may also differ in the frame below the entry stack
  pointer. The saved registers must still be restored.

### Why check every instruction?

[Regression.lean](lean/VB64/Regression.lean) prefixes the AArch64 encoder
and decoder with a load one byte beyond the source and a store of that same
byte. Final memory is unchanged by the prefix. Both added addresses depend
only on public inputs. The original result, trace and register proofs all pass.

The regression `probe_rejected` shows where the stronger contract catches
this. `Isa.Checked` in [Access.lean](lean/VB64/Access.lean) checks a guard
**before** every instruction, including the extra load. The regression also
checks the store independently. These synthetic programs stay out of the
generated assembly.

To follow the safety argument for a real routine, read these layers in order.

1. In the target's `Memory.lean`, `footprint` declares the base, offset,
   direction and width of a memory instruction. `footprint_effect` ties the
   declaration to `step`. A load depends only on its declared window and a
   store performs one `Mem.write` of the declared length. `footprint_leak`
   ties its address to the observation model.
2. `Access.Model.allowed` checks the whole interval against the original
   source, destination or permitted stack region. Natural-number arithmetic
   catches wraparound. Immutable literal loads must fit the table payload.
3. `verify_sound` proves the block checker sound. It tracks remaining read
   and write capacity, the length counter and stack depth. `motion_sound`
   relates register updates to each instruction. [AccessRules.lean](lean/VB64/AccessRules.lean)
   composes blocks, loops, tails and error paths.
4. Each `*_safe` theorem gives a checked execution with the same result
   and trace as the original execution. [Effects.lean](lean/VB64/Effects.lean)
   defines the caller's byte permissions. `Access.Model.checked_terminates`
   combines the mapping assumptions, correctness and safety to recover the
   same postcondition with permissions enforced at each machine address.

### Loop boundaries

A loop guard must cover every byte touched. The AVX2 encoder in
[X86/Code.lean](lean/VB64/X86/Code.lean) loads 16 bytes at offsets 0, 12,
24 and 36. The last load reaches byte 51. The loop consumes 48 input bytes
but needs **52 bytes** remaining. The four extra bytes stay available to
the next iteration or tail.

| Encode path | Minimum bytes remaining | Input consumed | Output written |
| --- | ---: | ---: | ---: |
| AArch64 NEON | 48 | 48 | 64 |
| AArch64 `encVec12` | 16 | 12 | 16 |
| ARMv7 NEON | 24 | 24 | 32 |
| x86-64 AVX2 | 52 | 48 | 64 |
| x86-64 SSSE3 | 28 | 24 | 32 |
| i686 SSSE3 | 16 | 12 | 16 |

Padded decoding reserves the last four characters for padding and trailing-bit
checks. The minimum includes that reservation. Unpadded decoding reserves
nothing, so subtract 4 from each minimum. It then handles 0 to 3 leftover
characters separately.

| Decode path | Minimum bytes remaining | Input consumed | Output written |
| --- | ---: | ---: | ---: |
| AArch64 NEON | 68 | 64 | 48 |
| ARMv7 NEON or x86-64 AVX2 | 36 | 32 | 24 |
| x86-64 or i686 SSSE3 | 20 | 16 | 12 |
| Single group before the final group | 8 | 4 | 3 |

### Branch and address traces

`*_ct` compares two executions of the same modeled routine. With equal public
arguments (source address, destination address and length), both take the same
branches and report the same data addresses even when the bytes differ.
DIT variants also fix the incoming DIT bit. The i686 comparison fixes ESP and
the three argument words. Vector lookups use registers (`tbl`, `tbx`, `vtbl`,
`vtbx`, `pshufb`). The decoder computes its result without a data-dependent branch.

The trace omits fixed literal loads, elapsed time, speculation and the return
value. The Go decoder branches on validity. The Python decoder also handles
output length and raises exceptions.

## Target guide

All four targets require little-endian byte order. Each symbol suffix
identifies an encoder and decoder pair, for both `vb64_` and `vb64url_`. The
Lean name of a `vb64url_` routine adds `Raw`, as in `encodeRaw` or
`decodeRawAvx2`. Inside a namespace, append `_correct`, `_ct`, `_abi` or
`_safe` to a routine name to find its theorem.

`routines_encodable` says that every printed instruction exists. The model
allows operands that the hardware does not have, such as a shift by 64, and
there the assembler could disagree with it.

| Target | Symbols after `vb64_encode_` or `vb64_decode_` | Lean namespace and program names |
| --- | --- | --- |
| [AArch64](lean/VB64/Arm/Code.lean) | `neon`, `neon_dit` | `VB64.Arm` — `encode`, `decode`, `encodeDit`, `decodeDit` |
| [ARMv7-A](lean/VB64/Arm32/Code.lean) | `armv7_neon` | `VB64.Arm32` — `encode`, `decode` |
| [x86-64](lean/VB64/X86/Code.lean) | `avx2`, `ssse3`, `x64` | `VB64.X86` — `encodeAvx2`, `encodeSsse3`, `encodeScalar` and decode counterparts |
| [i686](lean/VB64/X86_32/Code.lean) | `i686_ssse3`, `i686` | `VB64.X86_32` — `encodeSsse3`, `encodeScalar` and decode counterparts |

[dispatch.c](src/dispatch.c) selects the implementation. Query it with
`vb64_impl()`, `vb64.Impl()` in Go or `vb64.impl()` in Python. On targets
with runtime selection, concurrent probes publish one integer with an atomic
compare-and-exchange. Set any test overrides before the first call and start
a fresh process to change the selection. The first call reads them with
`getenv`, so make it before another thread may change the environment.

Each routine starts with a landing pad (`bti c`, `endbr64` or `endbr32`), and
the ELF files say so in a `.note.gnu.property` section. Without the note,
linking the library in would turn off BTI or CET for the whole program. The
routines are hidden symbols, so a shared library exports only the functions in
[vb64.h](include/vb64.h).

### AArch64

[Model](lean/VB64/Arm/Isa.lean) · [Encode](lean/VB64/Arm/EncodeMain.lean) · [Decode](lean/VB64/Arm/DecodeMain.lean) · [Memory](lean/VB64/Arm/Memory.lean) · [Trace and ABI](lean/VB64/Arm/Safety.lean) · [DIT](lean/VB64/Arm/Dit.lean)

AAPCS64 passes `dst`, `src` and `n` in `x0–x2` and returns the result in `x0`.
The routines preserve `x18–x30` and all of `v8–v15`. The encoder follows its
48-byte loop with `encVec12` and reuses `encCore` for the last groups.

When macOS reports `hw.optional.arm.FEAT_DIT` or Linux reports `HWCAP_DIT`,
dispatch chooses the data-independent timing (DIT) variants. Other systems
and failed probes use plain NEON. The wrapper reads the caller's DIT bit into
`x4`, enables DIT if needed and restores the bit on return. `encodeDit_dit`
and its three counterparts say that in every run, each instruction except the
wrapper's own DIT reads and writes starts with DIT on, and that the caller's
setting is restored. The regressions `ditNever` and `ditLate` are wrappers that
fail this. The printer emits `dsb nsh` and `isb` after enabling DIT.

DIT covers only the instructions on Arm's list, so the encoder uses `ins` and
`umov` where `fmov` would be shorter. [The assembly test](tests/assembly.sh)
checks the instructions and the barriers, which the model does not know about.

### ARMv7-A

[Model](lean/VB64/Arm32/Isa.lean) · [Encode](lean/VB64/Arm32/EncodeMain.lean) · [Decode](lean/VB64/Arm32/DecodeMain.lean) · [Memory](lean/VB64/Arm32/Memory.lean) · [Trace and ABI](lean/VB64/Arm32/Safety.lean)

The A32 hard-float build assumes **NEON is available** without a runtime check.
AAPCS passes the arguments in `r0–r2` and returns the result in `r0`. The
routines use no stack, preserve `r4–r11`, `sp`, `lr` and `d8–d15`, and return
with `bx lr`. Single-group loads and stores operate on lane zero. The model
uses [32-bit memory](lean/VB64/Arm32/Mem.lean).

### x86-64

[Model](lean/VB64/X86/Isa.lean) · [Encode](lean/VB64/X86/EncodeMain.lean) · [Decode](lean/VB64/X86/DecodeMain.lean) · [AVX2 encode](lean/VB64/X86/Avx.lean) · [AVX2 decode](lean/VB64/X86/DecodeAvx.lean) · [Memory](lean/VB64/X86/Memory.lean) · [Trace and ABI](lean/VB64/X86/Safety.lean)

System V AMD64 passes the arguments in `rdi`, `rsi` and `rdx` and returns the
result in `rax`. The routines preserve `rbx`, `rbp`, `rsp` and `r12–r15`.
Dispatch prefers AVX2, then SSSE3, then scalar. AVX2 selection also requires
SSSE3, AVX, OSXSAVE and XCR0 bits 1 and 2 so the OS saves XMM and YMM state.

The AVX2 paths process two 128-bit halves using the same lane operations as
SSSE3. Legacy SSE instructions preserve the upper half in the model. After
the AVX2 loop, `vzeroupper` precedes the SSSE3 loop and scalar tail. The
`*_high` theorems say that the upper halves are zero on return if they were at
entry. See [Vec.lean](lean/VB64/X86/Vec.lean) and
[DecodeSse.lean](lean/VB64/X86/DecodeSse.lean) for the shared vector reasoning.

### i686

[Model](lean/VB64/X86_32/Isa.lean) · [Encode](lean/VB64/X86_32/EncodeMain.lean) · [Decode](lean/VB64/X86_32/DecodeMain.lean) · [Memory](lean/VB64/X86_32/Memory.lean) · [Trace](lean/VB64/X86_32/Safety.lean) · [ABI](lean/VB64/X86_32/Abi.lean)

System V i386 passes the three arguments on the stack and returns the result
in `eax`. Dispatch chooses SSSE3 when available, otherwise scalar. To keep
the SSSE3 code position independent without RIP-relative addressing, the
prologue builds constant tables with `push imm32` and reads them with
`movdqu` relative to ESP.

Both buffers must be disjoint from `[esp − F, esp + 16)` at entry.
`F` is 160 bytes for SSSE3 encode, 144 for SSSE3 decode and 16 for scalar.
Only the frame below the original ESP is writable stack space. The routine
restores `ebx`, `esi`, `edi`, `ebp` and `esp`. [Frame.lean](lean/VB64/X86_32/Frame.lean)
and [Wrap.lean](lean/VB64/X86_32/Wrap.lean) connect the stack setup and
teardown to the body proofs.

### WebAssembly

[Model and encoder](lean/VB64/Wasm/Isa.lean) · [Programs](lean/VB64/Wasm/Code.lean) · [Encode](lean/VB64/Wasm/EncodeProof.lean) · [Decode](lean/VB64/Wasm/DecodeMain.lean) · [Memory](lean/VB64/Wasm/Memory.lean) · [Trace](lean/VB64/Wasm/Safety.lean)

`VB64.Wasm` has `encode`, `encodeRaw`, `decode` and `decodeRaw`, each with
`_correct`, `_ct` and `_safe`. There is no `_abi` theorem because a function's
locals are private to it. The code needs the SIMD128 extension and has no
scalar fallback.

One vector core encodes 12 bytes or decodes 16 characters. Shorter groups are
inserted into its low lane, so the loops and the leftovers share one proof. The
encode loop needs 16 bytes and consumes 12. The padded decode loop needs 20
characters and consumes 16, and the unpadded one needs 16.

Lean writes the binary module itself, so the trusted part is the encoder in
`Isa.lean` instead of an assembler. [wasm.ts](asm/wasm.ts) holds one module
per alphabet, in Base64. Each exports `memory`, `encode` and `decode`, and is
small enough for browsers that limit synchronous compilation to 4 KB.

An engine compiles the module again, and the trace theorems say nothing about
the machine code it produces. An access past the end of memory traps in
WebAssembly but wraps in the model. The `_safe` theorems rule out both.

### Return addresses

Preserving the stack pointer alone leaves a gap. The `return_slot` regression
sets the x86-64 destination equal to RSP. Encoding six zero bytes correctly
writes eight `A` characters over the saved return address.

The x86 `*_call_safe` theorems also prove preservation of the saved word.
On x86-64, `ReturnSlot` requires eight nonwrapping bytes at entry RSP
disjoint from the output. The i686 frame conditions already protect its
four-byte slot. Given read permission, `ReturnSafe.ret_checked` models the
printer's final `ret` separately, proving a permitted read, the original
target word and a stack pointer advanced by one word. Arm returns through
a preserved link register.

## Trust boundary

| Layer | What a reviewer must check |
| --- | --- |
| Specification | The alphabet, bit order, padding and rejection rules in [Spec.lean](lean/VB64/Spec.lean) match the intended protocol. |
| Machine model | `Exec`, observations, permissions, instruction semantics and byte-addressed memory match the relevant hardware behavior. See [64-bit memory](lean/VB64/Mem.lean) and the separate [ARMv7](lean/VB64/Arm32/Mem.lean) and [i686](lean/VB64/X86_32/Mem.lean) definitions. |
| Translation | The printers, assembler and linker preserve instruction meaning, labels and literal layout. For WebAssembly, the binary encoder and the engine do. `make check-asm` checks source equality only. |
| Environment | The caller provides mapped buffers, stack, executable code and a valid return target. Literal pools are separate immutable data in Lean. Real alignment, placement and separation from writable regions are assumptions. |
| Runtime | The ABI, CPU feature checks, C glue and bindings agree with the model. The trace results do not bound instruction latency or speculative execution. |

Lean's kernel checks the proofs. The `*_safe`, `*_ct` and `*_dit` proofs, and
the `*_abi` proofs outside i686, use only `propext`, `Classical.choice` and
`Quot.sound`. The rest also depend on compiled `bv_decide` LRAT checking,
visible as `_native.bv_decide.ax_*`: every `*_correct` and `*_call_safe` proof,
the i686 `*_abi` proofs and the theorems about the specification. This adds the
Lean compiler to the trusted base.

[Audit.lean](lean/VB64/Audit.lean) is part of the build. It fails if a theorem
depends on any other axiom, including `sorry`, or if a printed routine lacks one
of its theorems. It also runs each `bv_decide` check again. To inspect a
specific theorem, run `make proofs` and put the following in a temporary Lean
file.

```lean
import VB64

#print axioms VB64.X86.encodeAvx2_safe
#print axioms VB64.X86.encodeAvx2_call_safe
```

Run `lake env lean /path/to/file.lean` from `lean/`. For kernel replay of the
project modules, run `lake env leanchecker -v VB64` there. Replay retains the
compiled checker dependencies.

## Building and testing

Run `make` targets from the repository root. Native builds need a C compiler
with C11 atomics, an assembler and `ar`. The proof build uses `elan` and the
[repository's pinned Lean version](lean/lean-toolchain).

| Command | Purpose |
| --- | --- |
| `make` | Build `build/<arch>/libvb64.a` from the checked-in assembly and C dispatch. |
| `make shared` | Build `libvb64.dylib` on macOS, `libvb64.so` on Linux or `vb64.dll` on Windows in the same directory. |
| `make proofs` | Run `lake build` under `lean/`, including the negative controls and the axiom audit. |
| `make check-asm` | Build the proofs, emit to a separate directory and compare all generated files. |
| `make asm` | Regenerate the checked-in files after editing Lean, then run `make sync-go sync-js`. |
| `make sync-go` | Copy the header, dispatch, assembly and license into `go/` after editing the originals. |
| `make check-go` | Fail if those copies differ from the originals. |
| `make sync-js`, `make check-js` | The same for the WebAssembly modules and license in `js/`. |
| `make test` | Run native differential tests, guard pages, concurrent first use, and assembly and export checks. |
| `make test-tsan` | Instrument C dispatch with ThreadSanitizer and rerun the first-use race where supported. |
| `make go-test` | Run `make check-go`, then the Go tests with cgo for the selected architecture. |
| `make java`, `make java-test` | Build the jar with this platform's library, or build and test it. Needs JDK 22 or later. |
| `make js-test` | Run `make check-js`, then the TypeScript tests. Needs Node 24 or later and no packages. |
| `make py-test` | Build the CPython extension under `build/` and run the tests. Set `PYTHON` to choose an interpreter. |
| `make bench` | Measure native throughput and print the selected implementation. |

### Selecting a target

Use `ARCH=aarch64` or `ARCH=x86_64` for the 64-bit builds. By default the
Makefile uses the host's architecture. On Apple silicon, the following commands
exercise the x86-64 build under Rosetta.

```sh
make test ARCH=x86_64
VB64_FORCE_SCALAR=1 build/x86_64/test
VB64_FORCE_SSSE3=1 build/x86_64/test
ROSETTA_ADVERTISE_AVX=1 build/x86_64/test
```

The `VB64_FORCE_*` settings cap the selected instruction set. Check the
implementation name in the output, or set `VB64_EXPECT_IMPL` to the name that
the test should insist on. The Rosetta setting allows AVX
advertisement where supported. Native x86 performance requires native hardware.

Use explicit `ARCH` values for 32-bit Linux. The build expects
`arm-linux-gnueabihf-gcc` or `i686-linux-gnu-gcc`. Off target, the
[Makefile](Makefile) runs the binaries under QEMU with the matching sysroot.
Override `RUN` to supply another runner.

```sh
make test ARCH=armv7
make test ARCH=i686
VB64_FORCE_SCALAR=1 qemu-i386 -L /usr/i686-linux-gnu build/i686/test
```

The same `ARCH` selection works with `make go-test`. Normal `go build` and
`go test` commands work in [go/](go/) without running `make` first.
For Python, `python3 -m pip install .` compiles the extension, dispatch and all
four assembly files together. Each file is empty on the other architectures, so
universal macOS builds work too.

The 64-bit targets need 64-bit pointers. Builds for x32 and arm64_32 stop with
an error.

[The CI workflow](.github/workflows/ci.yml) checks the proofs and generated
assembly, tests Linux, macOS and Windows on both 64-bit architectures, and
runs the 32-bit targets under QEMU.

### Windows

Build with GCC or Clang from MinGW-w64, for example in an MSYS2 shell. The
Makefile recognizes Windows from the compiler, so cross builds work too.
Output goes to `build/windows-<arch>/`.

```sh
make test ARCH=x86_64 CC=gcc
make test ARCH=aarch64 CC=clang AR=llvm-ar
make shared ARCH=x86_64 CC=x86_64-w64-mingw32-gcc AR=x86_64-w64-mingw32-ar
```

The x86-64 assembly keeps its System V arguments on every OS. Windows passes
arguments in other registers and expects calls to preserve `rdi`, `rsi` and
`xmm6–xmm15`. The `sysv_abi` attribute in [dispatch.c](src/dispatch.c) makes
the C compiler move and save them, so that conversion is trusted, not proven.
Call the functions in [vb64.h](include/vb64.h), never the assembly symbols.
`vb64.dll` exports only the former. On ARM64 both conventions match.
DIT detection is not implemented there, so dispatch uses plain NEON.

MSVC cannot build the library. Builds for 32-bit Windows stop with an error, as
do Cygwin builds with Clang, which ignores `sysv_abi` there.
On x86-64, `python -m pip install .` works with the standard Windows Python
when MinGW-w64's `gcc` is on `PATH`. The Python package is untested on ARM64
Windows.

### Releasing

Pushing a `v*` tag runs [the release workflow](.github/workflows/release.yml).
It tests and collects Python wheels, the source package, the npm package, a jar
with every platform's library, the files for Maven Central, one archive of native
libraries per platform and a `SHA256SUMS` file in the `release` artifact. It
publishes nothing. Set the version in [pyproject.toml](pyproject.toml), which the
Maven files use too, and in [package.json](js/package.json) first. Go reads its
own tag for the same commit, for example `go/v0.1.0`, because its module is in a
subfolder. `make dist` builds the archive for one platform.

Maven Central wants every file signed. [java/sign.sh](java/sign.sh) takes
`verified-base64-<version>-maven-unsigned.tar.gz` from the artifact, signs its
files with your GPG key and makes the zip to upload. `make maven` builds the
unsigned archive locally, with a jar for this platform only. Once the version is
live, update it in [README.md](README.md) and [java/README.md](java/README.md).

### Regression coverage

- [The C suite](tests/test.c) checks RFC vectors, malformed input, 20,000
  randomized and boundary cases with corruptions, and all 256 byte values
  substituted at each position of three eight-byte templates. It runs once for
  each form of Base64. Read-only source pages catch writes even if they restore
  the original value. Each case runs with a guard page after both buffers and
  again with one before them. On DIT hardware the suite also checks restoration
  from both initial settings and exercises plain NEON. It calls every routine
  that the CPU supports with known values in the
  [saved registers](tests/regs.h), and checks that x86 dispatch chose the best.
- [The race test](tests/race.c) starts eight threads in a fresh process.
  [Assembly checks](tests/assembly.sh) test that all four DIT routines enable
  DIT, with its barriers, before their first load, and that unsupported targets
  do not build. [Export checks](tests/exports.sh) compare a shared library with
  [vb64.def](src/vb64.def).
- [Go tests](go/vb64_test.go) compare with the standard library, account
  for its newline behavior and exercise integer limits, short destinations and
  overlap. [Python tests](python/tests/test_vb64.py) check that calls keep no
  reference to their input. They also move an invalid character between the ends
  of a mutable buffer, always inserting the new one first. Both the bytearray and
  a read-only view must be rejected throughout.
  [TypeScript tests](js/test/index.test.ts) check that module memory is clear
  after every outcome.
- [Lean regressions](lean/VB64/Regression.lean) cover the one-past-end probe,
  DIT wrappers that enable it late or never, return-slot alias, short vector
  windows, truncated literals, stack boundaries and length arithmetic.

## Performance

These historical measurements predate the atomic dispatch and DIT barrier
changes. Use `make bench` for a current result. [The benchmark](bench/bench.c)
reports input GB/s using the fastest of five trials per size. Rows use the
original binary size. Decode throughput counts the encoded bytes it reads.

### Apple M5 Pro

The NEON measurements use plain NEON or DIT already enabled at entry.
The C comparison uses [the table-driven reference](tests/ref.h).

| bytes | encode NEON | encode ref | decode NEON | decode ref |
|---:|---:|---:|---:|---:|
| 16 | 5.8 | 4.3 | 0.66 | 0.51 |
| 64 | 14.4 | 4.4 | 2.3 | 0.45 |
| 256 | 20.6 | 4.2 | 6.6 | 0.41 |
| 4 KiB | 24.3 | 4.3 | 15.7 | 0.37 |
| 1 MiB | 24.5 | 4.4 | 17.1 | 0.38 |

When DIT was off at entry, enabling and restoring it added about 25 ns per
call in the original measurements. The extra cost was most visible on short
inputs. A caller with DIT already enabled skips both writes and the enable
barrier.

| bytes | encode, DIT off at entry | encode, DIT on at entry | decode, DIT off at entry | decode, DIT on at entry |
|---:|---:|---:|---:|---:|
| 16 | 0.57 | 5.8 | 0.41 | 0.65 |
| 64 | 2.2 | 14.4 | 1.5 | 2.3 |
| 256 | 7.1 | 20.9 | 4.9 | 7.0 |
| 1 KiB | 14.8 | 23.6 | 10.6 | 12.9 |
| 4 KiB | 21.3 | 24.5 | 14.9 | 15.9 |
| 1 MiB | 24.7 | 23.8 | 17.2 | 17.0 |

### Intel Xeon Platinum 8375C

Ice Lake at 2.9 GHz. On this machine AVX2 led SSSE3 at each measured size.

| bytes | encode AVX2 | encode SSSE3 | decode AVX2 | decode SSSE3 |
|---:|---:|---:|---:|---:|
| 256 | 3.7 | 3.0 | 4.7 | 4.2 |
| 4 KiB | 12.6 | 7.7 | 12.1 | 8.8 |
| 64 KiB | 14.8 | 8.6 | 13.4 | 9.4 |
| 1 MiB | 12.8 | 8.6 | 13.2 | 9.4 |

### Binding overhead on the M5 Pro

- **Go.** At 16 bytes, cgo overhead limited encoding to 0.69 GB/s versus
  2.6 GB/s for the standard library. The crossover was around 256 bytes.
  At 1 MiB, encode and decode reached 22.5 and 16.3 GB/s versus 3.5 and
  4.8 GB/s. Run `go test -bench .` in `go/`.
- **Java.** In a Linux container, 32 bytes took about 130 ns to encode against
  30 ns for `java.util.Base64`. From 64 KiB the two were about equal, at 10 to
  13 GB/s.
- **TypeScript.** Node 26 encoded and decoded at 0.2 to 0.3 GB/s for 32 bytes
  and about 7 GB/s for 1 MiB, including string conversion. `Buffer` was 2 to 5
  times faster.
- **Python.** Encoding 16 bytes took 27 ns versus 48 ns for
  `binascii.b2a_base64`. From 64 KiB, encode and decode reached about
  24.5 and 17.2 GB/s versus 4.6 and 6.0 GB/s for `binascii`.

A possible optimization is to adapt the AArch64 `encVec12` approach to
decoding and to other encoders. Any new short-input path needs its own
load-width checks and tail proofs.
