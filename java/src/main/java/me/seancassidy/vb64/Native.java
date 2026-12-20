package me.seancassidy.vb64;

import java.io.IOException;
import java.io.InputStream;
import java.lang.foreign.Arena;
import java.lang.foreign.FunctionDescriptor;
import java.lang.foreign.Linker;
import java.lang.foreign.MemorySegment;
import java.lang.foreign.SymbolLookup;
import java.lang.foreign.ValueLayout;
import java.lang.invoke.MethodHandle;
import java.nio.file.Files;
import java.nio.file.Path;
import java.util.Locale;

/** Loads the native library for this platform and binds its functions. */
final class Native {
  /** Path of a library to load instead of the one in the jar. */
  private static final String LIBRARY_PROPERTY = "me.seancassidy.vb64.library";

  private static final Linker LINKER = Linker.nativeLinker();
  private static final SymbolLookup LIBRARY = load();

  static final Function ENCODE = bind("vb64_encode");
  static final Function DECODE = bind("vb64_decode");
  static final Function URL_ENCODE = bind("vb64url_encode");
  static final Function URL_DECODE = bind("vb64url_decode");

  private Native() {}

  /** A function of (dst, src, length) that returns a length, or -1. */
  record Function(MethodHandle handle) {
    long call(MemorySegment dst, MemorySegment src, long length) {
      try {
        return (long) handle.invokeExact(dst, src, length);
      } catch (RuntimeException | Error e) {
        throw e; // Such as a full stack before the call.
      } catch (Throwable e) {
        throw new AssertionError("native calls throw no checked exceptions", e);
      }
    }
  }

  static String implementation() {
    MethodHandle handle =
        LINKER.downcallHandle(
            LIBRARY.find("vb64_impl").orElseThrow(), FunctionDescriptor.of(ValueLayout.ADDRESS));
    try {
      return ((MemorySegment) handle.invokeExact()).reinterpret(64).getString(0);
    } catch (RuntimeException | Error e) {
      throw e;
    } catch (Throwable e) {
      throw new AssertionError("native calls throw no checked exceptions", e);
    }
  }

  /**
   * {@code critical(true)} lets the native code use the Java arrays in place. The garbage collector
   * waits meanwhile, for roughly 0.1 ms per megabyte.
   */
  private static Function bind(String name) {
    return new Function(
        LINKER.downcallHandle(
            LIBRARY.find(name).orElseThrow(),
            FunctionDescriptor.of(
                ValueLayout.JAVA_LONG,
                ValueLayout.ADDRESS,
                ValueLayout.ADDRESS,
                ValueLayout.JAVA_LONG),
            Linker.Option.critical(true)));
  }

  private static SymbolLookup load() {
    String override = System.getProperty(LIBRARY_PROPERTY);
    return override != null ? open(Path.of(override).toAbsolutePath()) : extract();
  }

  private static SymbolLookup open(Path library) {
    return SymbolLookup.libraryLookup(library, Arena.global());
  }

  /** A library can only be loaded from a file, so copy it out of the jar. */
  private static SymbolLookup extract() {
    String os = os();
    String file =
        switch (os) {
          case "macos" -> "libvb64.dylib";
          case "windows" -> "vb64.dll";
          default -> "libvb64.so";
        };
    String resource = "native/" + os + "-" + arch() + "/" + file;
    try (InputStream in = Native.class.getResourceAsStream(resource)) {
      if (in == null) {
        throw new UnsupportedOperationException("vb64 has no native library at " + resource);
      }
      // Only this user can write to a new temporary directory.
      Path directory = Files.createTempDirectory("vb64");
      Path library = directory.resolve(file);
      try {
        Files.copy(in, library);
        return open(library);
      } finally {
        if (os.equals("windows")) {
          // Windows does not delete the file of a loaded library.
          directory.toFile().deleteOnExit();
          library.toFile().deleteOnExit();
        } else {
          // The mapping outlives the file. Leaving the file behind would fill the disk
          // with copies from processes that were killed.
          Files.deleteIfExists(library);
          Files.deleteIfExists(directory);
        }
      }
    } catch (IOException e) {
      throw new ExceptionInInitializerError(e);
    }
  }

  private static String os() {
    String name = System.getProperty("os.name").toLowerCase(Locale.ROOT);
    if (name.startsWith("mac")) return "macos";
    if (name.startsWith("windows")) return "windows";
    return name;
  }

  private static String arch() {
    String name = System.getProperty("os.arch");
    return name.equals("amd64") ? "x86_64" : name;
  }
}
