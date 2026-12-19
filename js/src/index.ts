/**
 * Strict RFC 4648 base64 and base64url, backed by WebAssembly that is proven
 * correct in Lean. This wrapper copies data in and out and is not proven.
 *
 * The proofs show that the module's branches and memory addresses do not
 * depend on the data. They do not cover the machine code an engine generates
 * from it, or the string conversions here.
 */

import { std, url } from "./wasm.ts";

/** Thrown when the input is not strict base64 of the expected form. */
export class Base64Error extends Error {
  override name = "Base64Error";
}

interface Exports {
  memory: WebAssembly.Memory;
  /** Returns the number of chars written. */
  encode(dst: number, src: number, length: number): number;
  /** Returns the number of bytes written, or -1. */
  decode(dst: number, src: number, length: number): number;
}

const PAGE = 65536;
/** The proofs need every buffer to end below 2^32. */
const MAX_MEMORY = 65535 * PAGE;

class Codec {
  readonly #source: string;
  readonly #encodedLength: (n: number) => number;
  readonly #decodedCapacity: (n: number) => number;
  #exports: Exports | undefined;

  constructor(source: string, encodedLength: (n: number) => number, decodedCapacity: (n: number) => number) {
    this.#source = source;
    this.#encodedLength = encodedLength;
    this.#decodedCapacity = decodedCapacity;
  }

  /** Compiled on first use, so that importing this file never fails. */
  #load(): Exports {
    if (this.#exports === undefined) {
      const code = Uint8Array.from(atob(this.#source), (c) => c.charCodeAt(0));
      const instance = new WebAssembly.Instance(new WebAssembly.Module(code));
      this.#exports = instance.exports as unknown as Exports;
    }
    return this.#exports;
  }

  /**
   * Lays out `length` input bytes at address 0 and the output after them,
   * grows memory to fit and runs `use`. Always clears what it used, because the
   * data may be secret.
   */
  #withBuffers<T>(length: number, capacity: number, use: (wasm: Exports, memory: Uint8Array, dst: number) => T): T {
    const wasm = this.#load();
    const dst = Math.ceil(length / 16) * 16;
    const end = dst + capacity;
    if (end > MAX_MEMORY) throw new RangeError("vb64: input too large");
    const missing = end - wasm.memory.buffer.byteLength;
    if (missing > 0) wasm.memory.grow(Math.ceil(missing / PAGE));
    const memory = new Uint8Array(wasm.memory.buffer);
    try {
      return use(wasm, memory, dst);
    } finally {
      memory.fill(0, 0, end);
    }
  }

  encode(data: Uint8Array): string {
    return this.#withBuffers(data.length, this.#encodedLength(data.length), (wasm, memory, dst) => {
      memory.set(data);
      const written = wasm.encode(dst, 0, data.length) >>> 0;
      return new TextDecoder().decode(memory.subarray(dst, dst + written));
    });
  }

  decode(text: string | Uint8Array): Uint8Array {
    const length = text.length;
    return this.#withBuffers(length, this.#decodedCapacity(length), (wasm, memory, dst) => {
      if (typeof text === "string") {
        // A char outside ASCII takes two bytes or more, so it cannot fit.
        const { read } = new TextEncoder().encodeInto(text, memory.subarray(0, length));
        if (read !== length) throw new Base64Error("invalid base64 input");
      } else {
        memory.set(text);
      }
      const written = wasm.decode(dst, 0, length);
      if (written === -1) throw new Base64Error("invalid base64 input");
      return memory.slice(dst, dst + (written >>> 0));
    });
  }
}

const standard = new Codec(
  std,
  (n) => Math.ceil(n / 3) * 4,
  (n) => Math.floor(n / 4) * 3,
);
const urlSafe = new Codec(
  url,
  (n) => Math.ceil((n * 4) / 3),
  (n) => Math.floor((n * 3) / 4),
);

/** Encodes bytes as padded base64. */
export function encode(data: Uint8Array): string {
  return standard.encode(data);
}

/**
 * Decodes padded base64. Throws {@link Base64Error} on whitespace, characters
 * outside the alphabet, bad padding and nonzero trailing bits, so each byte
 * string has exactly one accepted encoding.
 */
export function decode(text: string | Uint8Array): Uint8Array {
  return standard.decode(text);
}

/** Encodes bytes as unpadded base64url, the form JWTs use. */
export function encodeUrl(data: Uint8Array): string {
  return urlSafe.encode(data);
}

/**
 * Decodes unpadded base64url. Throws {@link Base64Error} on `=`, `+` and `/`,
 * and on everything that {@link decode} rejects.
 */
export function decodeUrl(text: string | Uint8Array): Uint8Array {
  return urlSafe.decode(text);
}
