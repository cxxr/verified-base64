package me.seancassidy.vb64;

import java.lang.foreign.MemorySegment;
import java.nio.charset.StandardCharsets;

/**
 * Strict RFC 4648 base64 and base64url, backed by assembly that is proven correct in Lean.
 *
 * <p>Every byte string has exactly one accepted encoding in each form. The decoders reject
 * whitespace, characters outside the alphabet, wrong padding and nonzero trailing bits, some of
 * which {@link java.util.Base64} accepts.
 *
 * <p>The proofs show that the assembly's branches and memory addresses do not depend on the data.
 * They do not cover this class or the conversions between strings and bytes.
 *
 * <p>All methods are safe for concurrent use. Do not modify an array while it is being encoded or
 * decoded.
 */
public final class VerifiedBase64 {
  private VerifiedBase64() {}

  /** Encodes bytes as padded base64. */
  public static String encode(byte[] data) {
    return encode(Native.ENCODE, data, (data.length + 2L) / 3 * 4);
  }

  /**
   * Decodes padded base64.
   *
   * @throws IllegalArgumentException if the text is not the one valid encoding of some byte string
   */
  public static byte[] decode(String text) {
    return decode(ascii(text));
  }

  /**
   * Decodes padded base64 from its ASCII bytes.
   *
   * @throws IllegalArgumentException if the text is not the one valid encoding of some byte string
   */
  public static byte[] decode(byte[] text) {
    return decode(Native.DECODE, text, text.length / 4 * 3);
  }

  /** Encodes bytes as unpadded base64url, the form JWTs use. */
  public static String encodeUrl(byte[] data) {
    return encode(Native.URL_ENCODE, data, (data.length * 4L + 2) / 3);
  }

  /**
   * Decodes unpadded base64url.
   *
   * @throws IllegalArgumentException if the text is not the one valid encoding of some byte string.
   *     Padding and the characters {@code +} and {@code /} are invalid.
   */
  public static byte[] decodeUrl(String text) {
    return decodeUrl(ascii(text));
  }

  /**
   * Decodes unpadded base64url from its ASCII bytes.
   *
   * @throws IllegalArgumentException if the text is not the one valid encoding of some byte string.
   *     Padding and the characters {@code +} and {@code /} are invalid.
   */
  public static byte[] decodeUrl(byte[] text) {
    return decode(Native.URL_DECODE, text, (int) (text.length * 3L / 4));
  }

  /** Names the implementation selected for this CPU, such as {@code aarch64-neon}. */
  public static String implementation() {
    return Native.implementation();
  }

  private static String encode(Native.Function encoder, byte[] data, long length) {
    if (length > Integer.MAX_VALUE - 8) {
      throw new IllegalArgumentException("input too large to encode");
    }
    byte[] text = new byte[(int) length];
    encoder.call(MemorySegment.ofArray(text), MemorySegment.ofArray(data), data.length);
    return new String(text, StandardCharsets.ISO_8859_1);
  }

  private static byte[] decode(Native.Function decoder, byte[] text, int capacity) {
    byte[] data = new byte[capacity];
    long written =
        decoder.call(MemorySegment.ofArray(data), MemorySegment.ofArray(text), text.length);
    if (written < 0) {
      throw new IllegalArgumentException("invalid base64 input");
    }
    return written == capacity ? data : java.util.Arrays.copyOf(data, (int) written);
  }

  /** Chars above U+00FF become {@code ?}, which neither alphabet contains. */
  private static byte[] ascii(String text) {
    return text.getBytes(StandardCharsets.ISO_8859_1);
  }
}
