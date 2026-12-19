import assert from "node:assert/strict";
import { randomBytes, randomInt } from "node:crypto";
import { describe, test } from "node:test";

import { Base64Error, decode, decodeUrl, encode, encodeUrl } from "../src/index.ts";

interface Form {
  name: string;
  encode: (data: Uint8Array) => string;
  decode: (text: string | Uint8Array) => Uint8Array;
  node: "base64" | "base64url";
  vectors: [string, string][];
  bad: string[];
}

const forms: Form[] = [
  {
    name: "base64",
    encode,
    decode,
    node: "base64",
    vectors: [["", ""], ["f", "Zg=="], ["fo", "Zm8="], ["foo", "Zm9v"], ["foob", "Zm9vYg=="], ["fooba", "Zm9vYmE="],
      ["foobar", "Zm9vYmFy"], ["\xfb\xff\xbf", "+/+/"]],
    bad: ["Zg", "Zg=", "Zh==", "Zm9=", "Z===", "====", "Zg==Zg==", "Zm9v\n", "Zm 9", "Zm9v=AAA", "-_-_"],
  },
  {
    name: "base64url",
    encode: encodeUrl,
    decode: decodeUrl,
    node: "base64url",
    vectors: [["", ""], ["f", "Zg"], ["fo", "Zm8"], ["foo", "Zm9v"], ["foob", "Zm9vYg"], ["fooba", "Zm9vYmE"],
      ["foobar", "Zm9vYmFy"], ["\xfb\xff\xbf", "-_-_"]],
    bad: ["Z", "Zg==", "Zm8=", "Zh", "Zm9", "Zm9vZ", "====", "Zm9v\n", "Zm 9", "+/+/"],
  },
];

for (const form of forms) {
  /** Node's decoder is lenient, so accept only what encodes back to the input. */
  const reference = (text: string): Buffer | null => {
    const bytes = Buffer.from(text, form.node);
    return bytes.toString(form.node) === text ? bytes : null;
  };

  const agrees = (text: string) => {
    const want = reference(text);
    if (want === null) assert.throws(() => form.decode(text), Base64Error, JSON.stringify(text));
    else assert.deepEqual(Buffer.from(form.decode(text)), want, text);
  };

  describe(form.name, () => {
    test("RFC 4648 vectors", () => {
      for (const [raw, text] of form.vectors) {
        const bytes = Buffer.from(raw, "latin1");
        assert.equal(form.encode(bytes), text);
        assert.deepEqual(Buffer.from(form.decode(text)), bytes);
      }
    });

    test("rejects anything but the one valid form", () => {
      for (const text of form.bad) assert.throws(() => form.decode(text), Base64Error, JSON.stringify(text));
    });

    test("rejects chars outside ASCII", () => {
      for (const char of ["é", "\u{1F9AD}", "\u0141", "\ud800", "\uff21", "\0"]) {
        for (const text of [`Zm9${char}`, `${char}m9v`, char.repeat(4), `Zm9v${char}`]) {
          assert.throws(() => form.decode(text), Base64Error, JSON.stringify(text));
        }
      }
    });

    test("matches Node on random data and corruptions", () => {
      for (let i = 0; i < 20000; i++) {
        const bytes = randomBytes(i < 300 ? i : randomInt(200));
        const text = form.encode(bytes);
        assert.equal(text, bytes.toString(form.node));
        agrees(text);
        if (text.length > 0) {
          const at = randomInt(text.length);
          agrees(text.slice(0, at) + String.fromCharCode(randomInt(128)) + text.slice(at + 1));
          agrees(text.slice(0, -1));
        }
      }
    });

    test("every byte in every position of the final group", () => {
      for (const base of ["QUJDQQ==", "QUJDQUI=", "QUJDQUJD", "QUJDQUI", "QUJDQQ"]) {
        for (let at = 0; at < base.length; at++) {
          for (let c = 0; c < 128; c++) agrees(base.slice(0, at) + String.fromCharCode(c) + base.slice(at + 1));
        }
      }
    });

    test("grows memory, and accepts bytes as well as strings", () => {
      for (const size of [65536, 1 << 20, (5 << 20) + 1]) {
        const bytes = randomBytes(size);
        const text = form.encode(bytes);
        assert.equal(text, bytes.toString(form.node));
        assert.ok(bytes.equals(form.decode(Buffer.from(text))));
      }
    });

    test("does not modify its input or return shared memory", () => {
      const bytes = Uint8Array.from([1, 2, 3, 4, 5]);
      const text = form.encode(bytes);
      const first = form.decode(text);
      form.decode(form.encode(Uint8Array.from([9, 9, 9, 9, 9])));
      assert.deepEqual(first, Uint8Array.from([1, 2, 3, 4, 5]));
      assert.deepEqual(bytes, Uint8Array.from([1, 2, 3, 4, 5]));
    });
  });
}

test("encodes a JWT header", () => {
  const header = new TextEncoder().encode('{"alg":"HS256","typ":"JWT"}');
  assert.equal(encodeUrl(header), "eyJhbGciOiJIUzI1NiIsInR5cCI6IkpXVCJ9");
});
