package me.seancassidy.vb64;

import java.nio.charset.StandardCharsets;
import java.util.Arrays;
import java.util.Base64;
import java.util.List;
import java.util.Map;
import java.util.Random;
import java.util.function.Function;
import java.util.stream.IntStream;

/** Differential tests against {@link java.util.Base64}. A plain program, so it needs no packages. */
public final class VerifiedBase64Test {
  /** One form of base64: our functions, the JDK's, and hand-written cases. */
  private record Form(
      String name,
      Function<byte[], String> encode,
      Function<String, byte[]> decode,
      Function<byte[], byte[]> decodeBytes,
      Base64.Encoder jdkEncoder,
      Base64.Decoder jdkDecoder,
      Map<String, String> vectors,
      List<String> bad) {

    /** The JDK decoder is lenient, so accept only what encodes back to the input. */
    byte[] reference(String text) {
      try {
        byte[] data = jdkDecoder.decode(text);
        return jdkEncoder.encodeToString(data).equals(text) ? data : null;
      } catch (IllegalArgumentException e) {
        return null;
      }
    }

    void rejects(String text) {
      try {
        decode.apply(text);
      } catch (IllegalArgumentException e) {
        return;
      }
      throw new AssertionError(name + " accepted " + quote(text));
    }

    void agrees(String text) {
      byte[] want = reference(text);
      if (want == null) {
        rejects(text);
      } else {
        check(Arrays.equals(decode.apply(text), want), name + " decoded " + quote(text) + " wrongly");
      }
    }
  }

  private static final List<Form> FORMS =
      List.of(
          new Form(
              "base64",
              VerifiedBase64::encode,
              VerifiedBase64::decode,
              VerifiedBase64::decode,
              Base64.getEncoder(),
              Base64.getDecoder(),
              Map.of(
                  "", "", "f", "Zg==", "fo", "Zm8=", "foo", "Zm9v", "foob", "Zm9vYg==", "fooba",
                  "Zm9vYmE=", "foobar", "Zm9vYmFy", "\u00fb\u00ff\u00bf", "+/+/"),
              List.of(
                  "Zg", "Zg=", "Zh==", "Zm9=", "Z===", "====", "Zg==Zg==", "Zm9v\n", "Zm 9",
                  "Zm9v=AAA", "-_-_")),
          new Form(
              "base64url",
              VerifiedBase64::encodeUrl,
              VerifiedBase64::decodeUrl,
              VerifiedBase64::decodeUrl,
              Base64.getUrlEncoder().withoutPadding(),
              Base64.getUrlDecoder(),
              Map.of(
                  "", "", "f", "Zg", "fo", "Zm8", "foo", "Zm9v", "foob", "Zm9vYg", "fooba",
                  "Zm9vYmE", "foobar", "Zm9vYmFy", "\u00fb\u00ff\u00bf", "-_-_"),
              List.of(
                  "Z", "Zg==", "Zm8=", "Zh", "Zm9", "Zm9vZ", "====", "Zm9v\n", "Zm 9", "+/+/")));

  public static void main(String[] args) {
    System.out.println("implementation: " + VerifiedBase64.implementation());
    for (Form form : FORMS) {
      vectors(form);
      nonAscii(form);
      random(form);
      finalGroups(form);
      large(form);
      concurrent(form);
      System.out.println(form.name + " passed");
    }
  }

  private static void vectors(Form form) {
    form.vectors.forEach(
        (raw, text) -> {
          byte[] data = raw.getBytes(StandardCharsets.ISO_8859_1);
          check(form.encode.apply(data).equals(text), form.name + " encoded " + quote(raw));
          check(Arrays.equals(form.decode.apply(text), data), form.name + " decoded " + text);
        });
    form.bad.forEach(form::rejects);
  }

  private static void nonAscii(Form form) {
    for (String c : List.of("\u00e9", "\u0141", "\ud83e\uddad", "\ud800", "\uff21", "\0", "?")) {
      for (String text : List.of("Zm9" + c, c + "m9v", c.repeat(4), "Zm9v" + c)) {
        form.rejects(text);
      }
    }
  }

  private static void random(Form form) {
    Random random = new Random(1);
    for (int i = 0; i < 40000; i++) {
      byte[] data = new byte[i < 300 ? i : random.nextInt(200)];
      random.nextBytes(data);
      String text = form.encode.apply(data);
      check(text.equals(form.jdkEncoder.encodeToString(data)), form.name + " encoded " + text);
      form.agrees(text);
      if (!text.isEmpty()) {
        StringBuilder changed = new StringBuilder(text);
        changed.setCharAt(random.nextInt(text.length()), (char) random.nextInt(256));
        form.agrees(changed.toString());
        form.agrees(text.substring(1));
      }
    }
  }

  private static void finalGroups(Form form) {
    for (String base : List.of("QUJDQQ==", "QUJDQUI=", "QUJDQUJD", "QUJDQUI", "QUJDQQ")) {
      for (int at = 0; at < base.length(); at++) {
        for (char c = 0; c < 256; c++) {
          form.agrees(base.substring(0, at) + c + base.substring(at + 1));
        }
      }
    }
  }

  private static void large(Form form) {
    byte[] data = new byte[(5 << 20) + 1];
    new Random(2).nextBytes(data);
    String text = form.encode.apply(data);
    check(text.equals(form.jdkEncoder.encodeToString(data)), form.name + " encoded 5 MiB wrongly");
    byte[] bytes = text.getBytes(StandardCharsets.US_ASCII);
    check(Arrays.equals(form.decodeBytes.apply(bytes), data), form.name + " decoded 5 MiB wrongly");
  }

  private static void concurrent(Form form) {
    IntStream.range(0, 2000)
        .parallel()
        .forEach(
            i -> {
              byte[] data = new byte[i];
              new Random(i).nextBytes(data);
              check(
                  Arrays.equals(form.decode.apply(form.encode.apply(data)), data),
                  form.name + " failed under concurrency");
            });
  }

  private static void check(boolean ok, String message) {
    if (!ok) throw new AssertionError(message);
  }

  private static String quote(String text) {
    StringBuilder out = new StringBuilder("\"");
    text.chars()
        .forEach(c -> out.append(c >= 32 && c < 127 ? (char) c : String.format("\\u%04x", c)));
    return out.append('"').toString();
  }
}
