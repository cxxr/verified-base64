import assert from "node:assert/strict";
import { randomBytes, randomInt } from "node:crypto";
import { describe, test } from "node:test";

import { Base64Error, decode, decodeUrl, encode, encodeUrl } from "../src/index.ts";

type Api = typeof import("../src/index.ts");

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

describe("arguments", () => {
  const encoders = [encode, encodeUrl] as ((data: unknown) => string)[];
  const decoders = [decode, decodeUrl] as ((text: unknown) => Uint8Array)[];

  test("anything but bytes is a TypeError", () => {
    const wrong = [undefined, null, 5, {}, [1, 2, 3], { length: 3 }, { length: 2.4e9 }, new ArrayBuffer(3),
      new DataView(new ArrayBuffer(3)), new Uint16Array(3), new Uint8ClampedArray(3), new String("Zm9v")];
    for (const value of wrong) {
      for (const f of [...encoders, ...decoders]) assert.throws(() => f(value), TypeError);
    }
    for (const f of encoders) assert.throws(() => f("seal"), TypeError);
  });

  test("a view covers only its own part of the buffer", () => {
    const buffer = Buffer.from("..seal..");
    assert.equal(encode(buffer.subarray(2, 6)), "c2VhbA==");
    assert.equal(encode(new Uint8Array(buffer.buffer, buffer.byteOffset + 2, 4)), "c2VhbA==");
  });

  test("a length that changes between reads changes nothing", () => {
    class Shifty extends Uint8Array {
      reads = 0;
      override get length() {
        return this.reads++ === 0 ? 3 : 6;
      }
    }
    assert.equal(encode(Shifty.from([115, 101, 97, 108])), "c2VhbA==");
    assert.deepEqual(decode(Shifty.from(Buffer.from("c2VhbA=="))), Uint8Array.from([115, 101, 97, 108]));
  });

  test("a resizable buffer works", () => {
    const buffer = new ArrayBuffer(4, { maxByteLength: 8 });
    const view = new Uint8Array(buffer);
    view.set([115, 101, 97, 108]);
    assert.equal(encode(view), "c2VhbA==");
    buffer.resize(6);
    assert.equal(encode(view), "c2VhbAAA");
  });
});

describe("memory", () => {
  /** A fresh copy of the package, and the memory of every module instance it makes. */
  let copies = 0;
  async function load(): Promise<{ api: Api; memories: WebAssembly.Memory[] }> {
    const memories: WebAssembly.Memory[] = [];
    const api: Api = await import(`../src/index.ts?copy=${copies++}`);
    const { Instance } = WebAssembly;
    WebAssembly.Instance = class extends Instance {
      constructor(module: WebAssembly.Module) {
        super(module);
        memories.push(this.exports.memory as WebAssembly.Memory);
      }
    };
    try {
      api.encode(new Uint8Array());
      api.encodeUrl(new Uint8Array());
    } finally {
      WebAssembly.Instance = Instance;
    }
    return { api, memories };
  }
  const isClear = (memory: WebAssembly.Memory) => Buffer.from(memory.buffer).every((byte) => byte === 0);

  test("is clear after success, bad input and a failed allocation", async () => {
    const { api, memories } = await load();
    assert.equal(memories.length, 2);
    const secret = randomBytes(3000);
    for (const [index, encode, decode] of [[0, api.encode, api.decode], [1, api.encodeUrl, api.decodeUrl]] as const) {
      const memory = memories[index]!;
      const text = encode(secret);
      assert.ok(isClear(memory));
      assert.ok(secret.equals(decode(text)));
      assert.ok(isClear(memory));
      for (const bad of [`${text.slice(0, -4)}!!!!`, `${text.slice(0, -4)}\u{1F9AD}AA`]) {
        assert.throws(() => decode(bad), api.Base64Error);
        assert.ok(isClear(memory));
      }
      memory.grow = () => {
        throw new RangeError("no memory");
      };
      assert.throws(() => encode(randomBytes(1 << 20)), RangeError);
      assert.ok(isClear(memory));
      assert.equal(encode(secret), text);
    }
  });

  test("holds buffers that end just before, at and just after a page", async () => {
    const aligned = (n: number) => Math.ceil(n / 16) * 16;
    const sizes = [];
    for (let n = 27000; n < 29000; n++) {
      if (Math.abs(aligned(n) + Math.ceil(n / 3) * 4 - 65536) <= 32) sizes.push(n);
    }
    assert.ok(sizes.length > 10);
    for (const size of sizes) {
      const { api } = await load();
      const bytes = randomBytes(size);
      assert.equal(api.encode(bytes), bytes.toString("base64"));
      assert.equal(api.encodeUrl(bytes), bytes.toString("base64url"));
    }
    for (let length = 37400; length < 37500; length++) {
      const { api } = await load();
      const bytes = randomBytes(Math.floor((length * 3) / 4));
      assert.ok(bytes.equals(api.decodeUrl(bytes.toString("base64url"))));
      assert.ok(bytes.equals(api.decode(bytes.toString("base64"))));
    }
  });

  test("a large call does not keep its memory", async () => {
    const { api } = await load();
    const { Instance } = WebAssembly;
    let instances = 0;
    WebAssembly.Instance = class extends Instance {
      constructor(module: WebAssembly.Module) {
        super(module);
        instances++;
      }
    };
    try {
      api.encode(randomBytes(1000));
      assert.equal(instances, 0);
      api.encode(new Uint8Array(20 << 20));
      api.encode(randomBytes(1000));
      api.encode(randomBytes(1000));
      assert.equal(instances, 1);
    } finally {
      WebAssembly.Instance = Instance;
    }
  });
});

test("encodes a JWT header", () => {
  const header = new TextEncoder().encode('{"alg":"HS256","typ":"JWT"}');
  assert.equal(encodeUrl(header), "eyJhbGciOiJIUzI1NiIsInR5cCI6IkpXVCJ9");
});
