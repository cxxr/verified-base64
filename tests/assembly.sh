#!/bin/sh
# Check the DIT enable sites, and that unsupported targets do not build.
set -eu

# Each *_dit routine turns DIT on, with its barriers, before its first load or
# store. Lean proves the order, and this checks the printed text.
awk '
  /^SYM\(/ { dit = /_dit\)/; on = 0; if (dit) ++routines }
  dit && /\.inst 0xd503415f/ {
    if (getline <= 0 || $1 != "dsb" || $2 != "nsh") exit 1
    if (getline <= 0 || $1 != "isb") exit 1
    on = 1; ++enables
  }
  dit && !on && $1 ~ /^(ld|st)/ { exit 1 }
  END { if (routines != 4 || enables != 4) exit 1 }
' asm/aarch64.S || { echo "a DIT routine runs with DIT off or without a barrier" >&2; exit 1; }

# DIT covers only the instructions on the list in Arm's description of the DIT
# register. The second list handles nothing but constants, lengths and pointers.
awk '
  BEGIN {
    n = split("add and asr bic ins ld3 ld4 ldr ldrb lsl lsr orn orr shl st3 st4 str strb strh sub tbl tbx umaxv umov ushl ushr", covered)
    for (i = 1; i <= n; i++) known[covered[i]]
    n = split("b b.eq b.hs b.lo b.ne cmp dsb hint isb mov movi mrs ret tst", public)
    for (i = 1; i <= n; i++) known[public[i]]
  }
  /^SYM\(/ { dit = /_dit\)/ }
  dit && /^    / && !($1 in known) { print $1; exit 1 }
' asm/aarch64.S || { echo "DIT may not cover this instruction" >&2; exit 1; }

check_rejection() {
  expected=$1
  shift
  if output=$("$@" 2>&1); then
    echo "accepted unsupported target with $*" >&2
    exit 1
  fi
  echo "$output" | grep -q "$expected" || {
    echo "$output" >&2
    exit 1
  }
}

# Use the host preprocessor so the negative tests need no cross toolchain.
endian_error='vb64 requires little-endian'
for endian in __ARMEB__ __AARCH64EB__; do
  check_rejection "$endian_error" ${CC:-cc} -E -D"$endian" -Iinclude src/dispatch.c -o /dev/null
done
check_rejection "$endian_error" ${CC:-cc} -E -D__arm__ -D__ARMEB__ asm/armv7.S -o /dev/null
check_rejection "$endian_error" ${CC:-cc} -E -D__aarch64__ -D__AARCH64EB__ asm/aarch64.S -o /dev/null
check_rejection 'vb64 on Windows needs' ${CC:-cc} -E -D_WIN32 -U__x86_64__ -U__aarch64__ -Iinclude src/dispatch.c -o /dev/null

pointer_error='vb64 needs 64-bit pointers'
for arch in x86_64 aarch64; do
  for file in src/dispatch.c asm/$arch.S; do
    # -U first: the host may define the other architecture.
    check_rejection "$pointer_error" ${CC:-cc} -E -U__x86_64__ -U__aarch64__ -D__${arch}__ \
      -U__SIZEOF_POINTER__ -D__SIZEOF_POINTER__=4 -Iinclude "$file" -o /dev/null
  done
done
check_rejection 'vb64 on Cygwin needs GCC' ${CC:-cc} -E -D__CYGWIN__ -D__clang__ -Iinclude src/dispatch.c -o /dev/null
