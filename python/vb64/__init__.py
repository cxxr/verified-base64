"""Verified base64: strict, constant-time RFC 4648 encoding and decoding.

The assembly routines are proven correct and constant time in Lean; this
binding and the C dispatch are trusted.
"""

from ._vb64 import Error, decode, encode, impl

__all__ = ["Error", "decode", "encode", "impl"]
