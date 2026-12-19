import base64
import binascii
import os
import random
import threading
import time
import unittest

import vb64


def canonical(s):
    try:
        out = base64.b64decode(s, validate=True)
    except binascii.Error:
        return None
    return out if base64.b64encode(out) == s else None


class EncodeTest(unittest.TestCase):
    def test_matches_stdlib(self):
        for n in list(range(200)) + [1 << 10, (1 << 16) + 1, 1 << 20]:
            data = os.urandom(n)
            self.assertEqual(vb64.encode(data), base64.b64encode(data), n)

    def test_buffer_types(self):
        data = os.urandom(100)
        want = base64.b64encode(data)
        self.assertEqual(vb64.encode(bytearray(data)), want)
        self.assertEqual(vb64.encode(memoryview(data)), want)
        self.assertEqual(vb64.encode(memoryview(data)[10:50]), base64.b64encode(data[10:50]))

    def test_rejects_str_and_noncontiguous(self):
        with self.assertRaises(TypeError):
            vb64.encode("abc")
        with self.assertRaises(BufferError):
            vb64.encode(memoryview(b"abcdef")[::2])


class DecodeTest(unittest.TestCase):
    def test_roundtrip(self):
        for n in list(range(200)) + [1 << 10, (1 << 16) + 1, 1 << 20]:
            data = os.urandom(n)
            enc = base64.b64encode(data)
            self.assertEqual(vb64.decode(enc), data, n)
            self.assertEqual(vb64.decode(enc.decode()), data, n)
            self.assertEqual(vb64.decode(bytearray(enc)), data, n)

    def test_strict_rejections(self):
        for bad in [b"A", b"AB", b"ABC", b"AB=", b"A===", b"====", b"AB=C", b"QR==",
                    b"QUJ=", b"AAAA AAAA", b"AAAA\n", b"AA-_", b"=AAA",
                    b"AAAA====", b"\x80AAA"]:
            with self.assertRaises(vb64.Error, msg=bad):
                vb64.decode(bad)

    def test_error_type(self):
        self.assertTrue(issubclass(vb64.Error, binascii.Error))
        self.assertTrue(issubclass(vb64.Error, ValueError))
        with self.assertRaises(ValueError):
            vb64.decode("é===")

    def test_agrees_with_canonical_stdlib(self):
        rng = random.Random(1)
        alphabet = b"ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/="
        for _ in range(20000):
            n = rng.choice([4, 8, 12, 16, 64, 68, 128])
            s = bytes(rng.choice(alphabet) for _ in range(n))
            if rng.random() < 0.5:
                s = base64.b64encode(os.urandom(rng.randrange(100)))
                if s and rng.random() < 0.5:
                    i = rng.randrange(len(s))
                    s = s[:i] + bytes([rng.randrange(256)]) + s[i + 1:]
            want = canonical(s)
            if want is None:
                with self.assertRaises(vb64.Error, msg=s):
                    vb64.decode(s)
            else:
                self.assertEqual(vb64.decode(s), want, s)

    def test_empty(self):
        self.assertEqual(vb64.decode(b""), b"")
        self.assertEqual(vb64.encode(b""), b"")


def url_encode(data):
    return base64.urlsafe_b64encode(data).rstrip(b"=")


def url_canonical(s):
    if set(s) & set(b"+/=") or len(s) % 4 == 1:
        return None
    try:
        out = base64.b64decode(s + b"=" * (-len(s) % 4), altchars=b"-_", validate=True)
    except binascii.Error:
        return None
    return out if url_encode(out) == s else None


class UrlTest(unittest.TestCase):
    def test_matches_stdlib(self):
        for n in list(range(200)) + [1 << 10, (1 << 16) + 1, 1 << 20]:
            data = os.urandom(n)
            enc = vb64.encode_url(data)
            self.assertEqual(enc, url_encode(data), n)
            self.assertEqual(vb64.decode_url(enc), data, n)
            self.assertEqual(vb64.decode_url(enc.decode()), data, n)

    def test_jwt_header(self):
        header = b'{"alg":"HS256","typ":"JWT"}'
        self.assertEqual(vb64.encode_url(header), b"eyJhbGciOiJIUzI1NiIsInR5cCI6IkpXVCJ9")

    def test_strict_rejections(self):
        for bad in [b"A", b"QR", b"QUJ", b"QQ==", b"QUI=", b"AAAAA", b"AA+/", b"AAAA\n", b"AA A", b"\x80AAA"]:
            with self.assertRaises(vb64.Error, msg=bad):
                vb64.decode_url(bad)

    def test_agrees_with_canonical_stdlib(self):
        rng = random.Random(2)
        for _ in range(20000):
            s = url_encode(os.urandom(rng.randrange(100)))
            if s and rng.random() < 0.7:
                i = rng.randrange(len(s))
                s = s[:i] + bytes([rng.choice(b"AZaz09-_+/= \n\x80")]) + s[i + 1:]
            want = url_canonical(s)
            if want is None:
                with self.assertRaises(vb64.Error, msg=s):
                    vb64.decode_url(s)
            else:
                self.assertEqual(vb64.decode_url(s), want, s)


class ThreadTest(unittest.TestCase):
    def test_always_invalid_mutable_buffer(self):
        # Install the new invalid byte before clearing the old one. A decode
        # that races the writer can incorrectly see only A's at both ends.
        buf = bytearray(b"A" * (4 << 20))
        buf[-1] = ord("!")
        self.assertRaises(vb64.Error, vb64.decode, buf)
        buf[0], buf[-1] = ord("!"), ord("A")
        self.assertRaises(vb64.Error, vb64.decode, buf)
        stop = threading.Event()

        def toggle():
            while not stop.is_set():
                buf[-1] = ord("!")
                buf[0] = ord("A")
                time.sleep(0.00005)
                buf[0] = ord("!")
                buf[-1] = ord("A")
                time.sleep(0.00005)

        thread = threading.Thread(target=toggle)
        thread.start()
        try:
            for src in (buf, memoryview(buf).toreadonly()):
                for _ in range(50):
                    self.assertRaises(vb64.Error, vb64.decode, src)
        finally:
            stop.set()
            thread.join()

    def test_parallel_large(self):
        data = os.urandom(1 << 20)
        enc = base64.b64encode(data)
        errors = []

        def work():
            for _ in range(5):
                if vb64.encode(data) != enc or vb64.decode(enc) != data:
                    errors.append(1)

        threads = [threading.Thread(target=work) for _ in range(4)]
        for t in threads:
            t.start()
        for t in threads:
            t.join()
        self.assertEqual(errors, [])


if __name__ == "__main__":
    print("vb64 impl:", vb64.impl())
    unittest.main()
