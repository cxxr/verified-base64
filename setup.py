import os
import platform
import sys

from setuptools import Extension, setup
from setuptools.command.build_ext import build_ext

ASM_BY_MACHINE = {
    "arm64": "aarch64.S",
    "aarch64": "aarch64.S",
    "x86_64": "x86_64.S",
    "amd64": "x86_64.S",
    "armv7l": "armv7.S",
    "i686": "i686.S",
    "i386": "i686.S",
}


def asm_source():
    machine = os.environ.get("VB64_ARCH") or platform.machine().lower()
    if machine not in ASM_BY_MACHINE:
        sys.exit(f"vb64: no assembly implementation for {machine!r}")
    return f"asm/{ASM_BY_MACHINE[machine]}"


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
            sources=["python/vb64/_vb64.c", "src/dispatch.c", asm_source()],
            include_dirs=["include"],
            depends=["include/vb64.h"],
        )
    ],
    cmdclass={"build_ext": BuildExt},
)
