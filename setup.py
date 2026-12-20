import sys

from setuptools import Extension, setup
from setuptools.command.build_ext import build_ext

# Each file is empty on the other architectures. The compiler decides, so that a
# universal2 build on macOS or a 32-bit Python on a 64-bit kernel gets the right one.
ASSEMBLY = ["asm/aarch64.S", "asm/armv7.S", "asm/i686.S", "asm/x86_64.S"]


class BuildExt(build_ext):
    def finalize_options(self):
        # MSVC cannot assemble the GNU syntax sources.
        if sys.platform == "win32" and self.compiler is None:
            self.compiler = "mingw32"
        super().finalize_options()

    def build_extensions(self):
        # Setuptools lowercases source names on Windows before checking them.
        self.compiler.src_extensions += [".S", ".s"]
        super().build_extensions()


setup(
    ext_modules=[
        Extension(
            "vb64._vb64",
            sources=["python/vb64/_vb64.c", "src/dispatch.c", *ASSEMBLY],
            include_dirs=["include"],
            depends=["include/vb64.h"],
        )
    ],
    cmdclass={"build_ext": BuildExt},
)
