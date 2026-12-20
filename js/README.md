# verified-base64 for TypeScript and JavaScript

Strict Base64 and base64url for browsers and Node, backed by WebAssembly that
is proven correct in Lean. No dependencies.

```sh
npm install verified-base64
```

```ts
import { encode, decode, encodeUrl, decodeUrl } from "verified-base64";

encode(new TextEncoder().encode("seal")); // "c2VhbA=="
decode("c2VhbA==");                       // Uint8Array [115, 101, 97, 108]
decode("c2VhbB==");                       // throws Base64Error (nonzero trailing bits)
encodeUrl(Uint8Array.of(0xfb, 0xff));     // "-_8"
decodeUrl("-_8");                         // Uint8Array [251, 255]
```

`encode` takes a `Uint8Array`, which includes Node's `Buffer`. `decode` takes a
string or the bytes of one. Anything else is a `TypeError`. Both decoders throw
`Base64Error` on whitespace, characters outside the alphabet, wrong padding and
nonzero trailing bits.
`Buffer.from(text, "base64")` accepts all of these. `Uint8Array.fromBase64`
with `lastChunkHandling: "strict"` still accepts whitespace.

`Buffer` is faster: 2 to 5 times in our measurements. Use this package when
accepting exactly one encoding of each value matters.

## Requirements

Chrome 91, Firefox 90, Safari 16.4 or Node 18, for WebAssembly SIMD and private
methods. The type declarations need TypeScript 5.7. A page with a Content
Security Policy needs `'wasm-unsafe-eval'` in `script-src`.

The engine's longest string limits `encode`. In Node and Chrome that is about
400 MB of input.

## What is proven

Lean checks that the module returns the specified result, stays inside the
buffers it is given, and takes the same branches and memory addresses for all
data of the same length. The proofs trust Lean's model of the WebAssembly
instructions and the encoder that writes them out. The engine then compiles the
module to machine code, and nothing here constrains that code, so this is not a
constant-time guarantee. The wrapper in
[index.ts](https://github.com/cxxr/verified-base64/blob/main/js/src/index.ts) is
tested, not proven. It clears the module's memory after every call, but cannot
clear your strings.

## Development

The source is in the [repository](https://github.com/cxxr/verified-base64).
`make js-test` in its root runs the tests with Node 24 or later and needs no
packages. `npm install && npm run build` in `js/` compiles the package.
`js/src/wasm.ts` is generated: see the
[implementation guide](https://github.com/cxxr/verified-base64/blob/main/IMPLEMENTATION.md#webassembly).
