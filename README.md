<p align="center">
  <img src="docs/seal.png" width="148" alt="A seal balancing a golden 64 cube on its nose">
</p>

<h1 align="center">verified-base64</h1>

<p align="center">
  Strict Base64 for C, Go, Java, Python and TypeScript. Handwritten assembly with proofs checked by Lean 4.
</p>

Every byte string has exactly one accepted encoding. `c2VhbA==` decodes to
`seal`, but `c2VhbB==` fails because the unused bits are nonzero. The decoder
also rejects whitespace, missing padding and characters outside the standard
RFC 4648 alphabet.

The same rules apply to unpadded base64url, the form JWTs use, through a
separate set of functions. Each form rejects the other's characters.

## Try it

Run the examples from the repository root on AArch64 or x86-64 Linux or macOS
with a C compiler that supports C11 atomics. The assembly ships with the
source, so you can build without Lean. For Windows, see the
[MinGW instructions](IMPLEMENTATION.md#windows). For ARMv7 and i686, see the [32-bit build instructions](IMPLEMENTATION.md#selecting-a-target).

### Python

In a CPython 3.9+ virtual environment, run `python3 -m pip install .`.

```python
import vb64

print(vb64.encode(b"seal"))     # b'c2VhbA=='
print(vb64.decode("c2VhbA=="))  # b'seal'
print(vb64.encode_url(b"\xfb\xff"))  # b'-_8'
print(vb64.impl())              # Selected CPU implementation
```

Invalid Base64 raises `vb64.Error`. See the [Python API](python/README.md).

<details>
<summary><strong>C</strong> · Build and run a round trip</summary>

Save this as `seal.c`. Keep the buffers separate and reserve the
[full decode capacity](IMPLEMENTATION.md#buffer-contract) even for padded input.

```c
#include <stdio.h>
#include "vb64.h"

int main(void) {
    const uint8_t src[] = "seal";
    uint8_t text[8], out[VB64_DECODE_CAPACITY(8)];
    size_t n = vb64_encode_checked(text, sizeof text, src, sizeof src - 1);
    if (n == SIZE_MAX) return 1;
    ptrdiff_t len = vb64_decode(out, text, n);
    if (len < 0) return 1;
    fwrite(out, 1, (size_t)len, stdout);
    putchar('\n');
}
```

```sh
make
arch=$(uname -m | sed 's/arm64/aarch64/')
cc -Iinclude seal.c "build/$arch/libvb64.a" -o seal
./seal
```

</details>

<details>
<summary><strong>Go</strong> · Build and run a round trip</summary>

Save this as `seal.go`. The [Go package](go/vb64.go) uses cgo and Go 1.22+.

```go
package main

import (
    "fmt"

    vb64 "github.com/plaid/verified-base64/go"
)

func main() {
    encoded := vb64.EncodeToString([]byte("seal"))
    decoded, err := vb64.DecodeString(encoded)
    if err != nil {
        panic(err)
    }
    fmt.Println(encoded, string(decoded)) // c2VhbA== seal
}
```

```sh
(cd go && go run ../seal.go)
```

</details>

<details>
<summary><strong>Java</strong> · Java 22 and later, without JNI</summary>

```java
import com.plaid.vb64.VerifiedBase64;

String text = VerifiedBase64.encode("seal".getBytes()); // c2VhbA==
byte[] data = VerifiedBase64.decode(text);              // the bytes of "seal"
```

Build the jar with `make java`. See the [Java package](java/README.md).

</details>

<details>
<summary><strong>TypeScript</strong> · Browsers and Node, through WebAssembly</summary>

```ts
import { encode, decode } from "verified-base64";

console.log(encode(new TextEncoder().encode("seal"))); // c2VhbA==
console.log(new TextDecoder().decode(decode("c2VhbA=="))); // seal
```

See the [TypeScript package](js/README.md).

</details>

## What Lean checks

![The same 32 routines in Lean are checked by proofs and printed as assembly for AArch64, ARMv7, x86-64 and i686.](docs/verification.svg)

Lean checks that each routine returns the specified result, stays within
permitted memory and preserves the required registers. With public inputs
such as length and buffer addresses held fixed, changing the input bytes
leaves the modeled branches and memory addresses unchanged.

A WebAssembly version of the same routines has the same proofs, apart from
the registers, which a WebAssembly function cannot share with its caller.

The proofs stop at the instruction model. The printer, toolchain, CPU dispatch,
language bindings and actual hardware timing remain outside that guarantee.

Run `make test` for native tests. With Lean installed through `elan`, run
`make check-asm` to check the proofs and compare the generated assembly with
the checked-in files.

**[Implementation guide](IMPLEMENTATION.md)** · [Target support](IMPLEMENTATION.md#target-guide) · [Tests](IMPLEMENTATION.md#building-and-testing) · [Benchmarks](IMPLEMENTATION.md#performance) · [MIT license](LICENSE)
