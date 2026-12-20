#!/bin/sh
# Check that a shared library exports the functions in src/vb64.def and nothing else.
set -eu
want=$(sed -n 's/^ *\(vb64[a-z0-9_]*\).*/\1/p' src/vb64.def | sort)
case $1 in
  *.dylib) have=$(nm -gU "$1" | awk '{print substr($NF, 2)}' | sort) ;;
  *.so) have=$(nm -D --defined-only "$1" | awk '{print $NF}' | grep -v '^_' | sort) ;;
  *) exit 0 ;; # A DLL is linked with vb64.def itself.
esac
[ "$have" = "$want" ] || {
  printf 'exports of %s:\n%s\nwant:\n%s\n' "$1" "$have" "$want" >&2
  exit 1
}
