<p align="center">
  <img src="docs/seal.png" width="148" alt="A seal balancing a golden 64 cube on its nose">
</p>

<h1 align="center">verified-base64</h1>

<p align="center">
  Strict Base64 for C, Go, Java, Python and TypeScript. Handwritten assembly with proofs checked by Lean 4.
</p>

Every byte string has exactly one accepted encoding. `c2VhbA==` decodes to
`seal`, but `c2VhbB==` fails because the unused bits are nonzero. The decoders
also reject whitespace, wrong padding and characters outside the alphabet. The
built-in decoders in Node and Java accept both strings, which matters when you
compare, sign or cache encoded values.

There are two forms, with separate functions. Each rejects the other's
characters. Line breaks are invalid too, so unwrap PEM or MIME text first.

| Form | Characters 62 and 63 | Padding | Used for |
| --- | --- | --- | --- |
| Base64 | `+` `/` | Required | Most APIs and `data:` URLs |
| Base64url | `-` `_` | None | JWTs and URLs |

| Language | Base64 | Base64url | Needs |
| --- | --- | --- | --- |
| [C](include/vb64.h) | `vb64_encode`, `vb64_decode` | `vb64url_encode`, `vb64url_decode` | GCC or Clang |
| [Go](go/vb64.go) | `EncodeToString`, `DecodeString` | `EncodeURLToString`, `DecodeURLString` | Go 1.22, cgo |
| [Java](java/README.md) | `encode`, `decode` | `encodeUrl`, `decodeUrl` | Java 22 |
| [Python](python/README.md) | `encode`, `decode` | `encode_url`, `decode_url` | CPython 3.9 |
| [TypeScript](js/README.md) | `encode`, `decode` | `encodeUrl`, `decodeUrl` | A browser or Node with WebAssembly SIMD |

The standard libraries of Go and Java are faster on short inputs, because
calling into native code has a fixed cost. Node's `Buffer` is faster at every
size. See the [benchmarks](IMPLEMENTATION.md#performance).

## Try it

Python, Go, Java and TypeScript install with their usual tools. C builds from a
checkout of this repository. Go and C need a C compiler that supports C11
atomics. The generated code ships with the source, so you can build without
Lean. There are separate instructions for [Windows](IMPLEMENTATION.md#windows),
[ARMv7 and i686](IMPLEMENTATION.md#selecting-a-target).

### Python

```sh
pip install vb64
```

```python
import vb64

print(vb64.encode(b"seal"))          # b'c2VhbA=='
print(vb64.decode("c2VhbA=="))       # b'seal'
print(vb64.encode_url(b"\xfb\xff"))  # b'-_8'
print(vb64.impl())                   # Selected CPU implementation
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
<summary><strong>Go</strong> · Install and run a round trip</summary>

Save this as `seal.go`. The [Go package](go/vb64.go) uses cgo and Go 1.22+.

```go
package main

import (
    "fmt"

    vb64 "github.com/cxxr/verified-base64/go"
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
go mod init seal
go get github.com/cxxr/verified-base64/go
go run seal.go
```

</details>

<details>
<summary><strong>Java</strong> · Install and run a round trip</summary>

The [Java package](java/README.md) is on Maven Central as
`me.seancassidy:verified-base64:0.1.1`. It needs JDK 22 or later and uses no
JNI. To try it without a build tool, save this as `Seal.java`.

```java
import me.seancassidy.vb64.VerifiedBase64;

public class Seal {
    public static void main(String[] args) {
        String text = VerifiedBase64.encode("seal".getBytes());
        System.out.println(text + " " + new String(VerifiedBase64.decode(text))); // c2VhbA== seal
    }
}
```

```sh
curl -O https://repo1.maven.org/maven2/me/seancassidy/verified-base64/0.1.1/verified-base64-0.1.1.jar
java --enable-native-access=ALL-UNNAMED -cp verified-base64-0.1.1.jar Seal.java
```

</details>

<details>
<summary><strong>TypeScript</strong> · Install and run a round trip</summary>

Save this as `seal.mts`. The [TypeScript package](js/README.md) runs as
WebAssembly and needs no C compiler. Node 24 or later runs TypeScript directly.

```ts
import { decode, encode } from "verified-base64";

const text = encode(new TextEncoder().encode("seal"));
console.log(text, new TextDecoder().decode(decode(text))); // c2VhbA== seal
```

```sh
npm install verified-base64
node seal.mts
```

</details>

## What Lean checks

![The same 32 routines in Lean are checked by proofs and printed as assembly for AArch64, ARMv7, x86-64 and i686.](docs/verification.svg)

Lean checks that each routine returns the specified result, stays within
permitted memory and preserves the required registers. With public inputs
such as length and buffer addresses held fixed, changing the input bytes
leaves the modeled branches and memory addresses unchanged.

Four more routines target WebAssembly. They have the same proofs except the one
about registers, because a WebAssembly function shares none with its caller.

The proofs stop at the instruction model. The printer, toolchain, CPU dispatch,
language bindings and actual hardware timing remain outside that guarantee. So
does the machine code that an engine generates from WebAssembly.

Run `make test` for the native tests, or `make go-test`, `make java-test`,
`make js-test` or `make py-test` for a language. With Lean installed through
`elan`, run `make check-asm` to check the proofs and compare the generated code
with the checked-in files.

## Credits

Inspired by [verified-garbage](https://github.com/pyca/verified-garbage) by Alex Gaynor
and Paul Kehrer, which writes cryptography as assembly proven correct in Lean.

**[Implementation guide](IMPLEMENTATION.md)** · [Target support](IMPLEMENTATION.md#target-guide) · [Tests](IMPLEMENTATION.md#building-and-testing) · [Benchmarks](IMPLEMENTATION.md#performance) · [MIT license](LICENSE)
