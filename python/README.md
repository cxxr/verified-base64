# vb64 for Python

Python bindings for the verified base64 library in this repository.

```python
import vb64

vb64.encode(b"hello")      # b'aGVsbG8='
vb64.decode(b"aGVsbG8=")   # b'hello'
vb64.decode("aGVsbG8=")    # ASCII str is accepted too
vb64.decode(b"aGVsbG9=")   # raises vb64.Error (non-zero trailing bits)
vb64.impl()                # 'aarch64-neon'
```

`encode` takes any bytes-like object. `decode` takes a bytes-like object or an
ASCII `str`, and raises `vb64.Error` (a subclass of `binascii.Error`) on
whitespace, non-alphabet characters, bad padding or non-zero trailing bits.
Inputs of 64 KiB or more are converted with the GIL released.

Install from this directory with `pip install .`, or build in place for the
tests with `make py-test` from the repository root.
