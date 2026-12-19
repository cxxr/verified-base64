"""Strict RFC 4648 base64 backed by assembly verified in Lean.

The branch and address proofs cover the modeled assembly. Python decoding
branches on validity and output length. Keep input stable during each call.
"""

from ._vb64 import Error, decode, decode_url, encode, encode_url, impl

__all__ = ["Error", "decode", "decode_url", "encode", "encode_url", "impl"]
