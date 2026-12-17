import os
import platform
import sys

from setuptools import Extension, setup
from setuptools.command.build_ext import build_ext

ROOT = os.path.relpath(os.path.join(os.path.dirname(os.path.abspath(__file__)), ".."))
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
    return os.path.join(ROOT, "asm", ASM_BY_MACHINE[machine])


class BuildExt(build_ext):
    def build_extensions(self):
        self.compiler.src_extensions.append(".S")
        super().build_extensions()


setup(
    ext_modules=[
        Extension(
            "vb64._vb64",
            sources=["vb64/_vb64.c", os.path.join(ROOT, "src", "dispatch.c"), asm_source()],
            include_dirs=[os.path.join(ROOT, "include")],
        )
    ],
    cmdclass={"build_ext": BuildExt},
)
