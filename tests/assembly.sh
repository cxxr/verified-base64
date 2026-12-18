#!/bin/sh
# Check both enable sites and reject both big-endian Arm build paths.
set -eu

awk '
  /\.inst 0xd503415f/ {
    if (getline <= 0 || $1 != "dsb" || $2 != "nsh") exit 1
    if (getline <= 0 || $1 != "isb") exit 1
    ++count
  }
  END { if (count != 2) exit 1 }
' asm/aarch64.S || { echo "missing DIT enable barrier" >&2; exit 1; }

check_rejection() {
  if output=$("$@" 2>&1); then
    echo "accepted unsupported byte order with $*" >&2
    exit 1
  fi
  echo "$output" | grep -q 'vb64 requires little-endian' || {
    echo "$output" >&2
    exit 1
  }
}

# Use the host preprocessor so the negative tests need no cross toolchain.
for endian in __ARMEB__ __AARCH64EB__; do
  check_rejection ${CC:-cc} -E -D"$endian" -Iinclude src/dispatch.c -o /dev/null
done
check_rejection ${CC:-cc} -E -D__arm__ -D__ARMEB__ asm/armv7.S -o /dev/null
check_rejection ${CC:-cc} -E -D__aarch64__ -D__AARCH64EB__ asm/aarch64.S -o /dev/null
