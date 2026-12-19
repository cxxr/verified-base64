# vb64 for Python

Python bindings for the verified base64 library in this repository.

```python
import vb64

vb64.encode(b"hello")      # b'aGVsbG8='
vb64.decode(b"aGVsbG8=")   # b'hello'
vb64.decode("aGVsbG8=")    # ASCII str is accepted too
vb64.decode(b"aGVsbG9=")   # raises vb64.Error (non-zero trailing bits)
vb64.encode_url(b"\xfb\xff")  # b'-_8'
vb64.decode_url("-_8")     # b'\xfb\xff'
vb64.impl()                # 'aarch64-neon'
```

`encode` takes any bytes-like object. `decode` takes a bytes-like object or an
ASCII `str`, and raises `vb64.Error` (a subclass of `binascii.Error`) on
whitespace, non-alphabet characters, bad padding or non-zero trailing bits.
`encode_url` and `decode_url` do the same for unpadded base64url, the form
JWTs use. `decode_url` rejects `=`, `+` and `/`.
At 64 KiB and above the extension releases the GIL for exact `bytes` inputs
and for ASCII strings on decode. It keeps the GIL for other buffers, including
read-only views with potentially writable aliases. Keep the storage stable for
the whole call. Synchronize native writers or use an immutable copy. The
extension requires the GIL and no longer opts into free-threaded execution.
The Python decoder branches on validity and output length.

From the repository root, install with `pip install .` or build in place and
run the tests with `make py-test`. On Windows, put MinGW-w64's `gcc` on `PATH`
first.
