# vb64 for Python

Strict Base64 and base64url for CPython, backed by assembly that is proven
correct in Lean.

```sh
pip install vb64
```

```python
import vb64

vb64.encode(b"hello")         # b'aGVsbG8='
vb64.decode(b"aGVsbG8=")      # b'hello'
vb64.decode("aGVsbG8=")       # ASCII str is accepted too
vb64.decode(b"aGVsbG9=")      # raises vb64.Error (non-zero trailing bits)
vb64.encode_url(b"\xfb\xff")  # b'-_8'
vb64.decode_url("-_8")        # b'\xfb\xff'
vb64.impl()                   # 'aarch64-neon-dit'
```

`encode` takes any bytes-like object. `decode` takes a bytes-like object or an
ASCII `str`, and raises `vb64.Error` (a subclass of `binascii.Error`) on
whitespace, non-alphabet or non-ASCII characters, bad padding or non-zero
trailing bits. `encode_url` and `decode_url` do the same for unpadded base64url,
the form JWTs use. `decode_url` rejects `=`, `+` and `/`.

## Requirements

CPython 3.9 or later. There are wheels for Linux and macOS on x86-64 and ARM64,
and for Windows on x86-64. Elsewhere `pip` builds from source, which needs GCC or
Clang. On Windows, put MinGW-w64's `gcc` on `PATH` first. The extension requires
the GIL, so there are no wheels for free-threaded Python.

## Threads

At 64 KiB and above the extension releases the GIL for exact `bytes` inputs and
for ASCII strings on decode. It keeps the GIL for other buffers, including
read-only views with potentially writable aliases. Keep the storage stable for
the whole call. Synchronize native writers or use an immutable copy.

## What is proven

Lean checks that the assembly returns the specified result, stays inside its
buffers, and takes the same branches and memory addresses for all data of the
same length. This wrapper and the C code that selects an implementation for the
CPU are tested, not proven. The decoder branches on validity and output length.
See the
[trust boundary](https://github.com/cxxr/verified-base64/blob/main/IMPLEMENTATION.md#trust-boundary).

## Development

The source is in the [repository](https://github.com/cxxr/verified-base64).
`make py-test` in its root builds the extension and runs the tests.
