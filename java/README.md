# verified-base64 for Java

Strict Base64 and base64url for Java 22 and later, backed by assembly that is
proven correct in Lean. No dependencies.

```kotlin
implementation("me.seancassidy:verified-base64:0.1.1") // Gradle
```

```xml
<dependency>
  <groupId>me.seancassidy</groupId>
  <artifactId>verified-base64</artifactId>
  <version>0.1.1</version>
</dependency>
```

```java
import me.seancassidy.vb64.VerifiedBase64;

VerifiedBase64.encode("seal".getBytes());               // "c2VhbA=="
VerifiedBase64.decode("c2VhbA==");                      // the bytes of "seal"
VerifiedBase64.decode("c2VhbB==");                      // IllegalArgumentException
VerifiedBase64.encodeUrl(new byte[] {(byte) 0xfb, -1}); // "-_8"
VerifiedBase64.decodeUrl("-_8");                        // {(byte) 0xfb, -1}
```

The decoders throw `IllegalArgumentException` on whitespace, characters outside
the alphabet, wrong padding and nonzero trailing bits. `java.util.Base64`
rejects whitespace but accepts both `c2VhbB==` and `c2VhbA` for `seal`.

The JDK is faster below about 64 KiB, and by 4 to 6 times at 32 bytes, because
every call into native code has a fixed cost. Larger inputs run at about the
same speed. Use this package when accepting exactly one encoding of each value
matters.

## Requirements

- Java 22 or later, for the [foreign function API](https://openjdk.org/jeps/454).
- Start Java with `--enable-native-access=ALL-UNNAMED`, or with
  `--enable-native-access=me.seancassidy.vb64` if the jar is on the module path.
  Java prints a warning without it, and will refuse to load the library in a
  future release.
- Linux with glibc, macOS or Windows, on x86-64 or ARM64. The jar holds a
  native library for each. It is copied to a new temporary directory and loaded
  from there. Linux and macOS delete the copy at once. Windows may leave it
  behind. Set `-Dme.seancassidy.vb64.library=/path/to/library` to load your own
  build instead.

## What is proven

Lean checks the assembly. This wrapper, the C code that selects an
implementation for the CPU and the conversions between `String` and `byte[]`
are tested, not proven. See the
[trust boundary](../IMPLEMENTATION.md#trust-boundary).

Native code works on the Java arrays in place, so the garbage collector waits
for each call. That takes roughly 0.1 ms per megabyte.

## Development

`make java` in the repository root builds `build/java/verified-base64.jar` with a
library for this platform. `make java-test` builds it and tests against
`java.util.Base64`. Both need only a JDK and a C compiler.
