// Package vb64 wraps the verified base64 library through cgo.
//
// Verification covers the modeled assembly. The wrapper and C dispatch are
// trusted. Keep src stable during each call.
//
// The C and assembly files in this directory are copies, because Go compiles
// only what is inside the package. Edit the originals in the repository root,
// then run `make sync-go`.
package vb64

/*
#cgo arm CFLAGS: -march=armv7-a -mfpu=neon
#include "vb64.h"
*/
import "C"

import (
	"errors"
	"math"
	"unsafe"
)

// ErrInvalid is returned when the input is not strict RFC 4648 padded base64.
var ErrInvalid = errors.New("vb64: invalid base64 input")

// EncodedLen panics if n is negative or the encoded length cannot fit in an int.
func EncodedLen(n int) int {
	if n < 0 || n > (math.MaxInt/4)*3 {
		panic("vb64: invalid input length")
	}
	return (n + 2) / 3 * 4
}

// DecodedLenMax returns the destination capacity Decode needs for n characters.
func DecodedLenMax(n int) int { return n / 4 * 3 }

// Encode writes the padded base64 encoding of src to dst and returns
// EncodedLen(len(src)). It panics if the length overflows int, dst is too
// short or the output overlaps src.
// The assembly's branches and addresses are independent of src contents.
func Encode(dst, src []byte) int {
	need := EncodedLen(len(src))
	if len(dst) < need {
		panic("vb64: Encode destination too short")
	}
	checkDisjoint(dst[:need], src)
	return int(C.vb64_encode(bytePtr(dst), bytePtr(src), C.size_t(len(src))))
}

// EncodeToString returns the padded base64 encoding of src.
func EncodeToString(src []byte) string {
	dst := make([]byte, EncodedLen(len(src)))
	Encode(dst, src)
	return unsafe.String(unsafe.SliceData(dst), len(dst))
}

// Decode strictly decodes src into dst and returns the number of bytes
// written. Non-alphabet characters (including whitespace), bad padding and
// non-zero trailing bits are rejected with ErrInvalid; dst contents are then
// unspecified. It panics if dst is shorter than DecodedLenMax(len(src)) or
// overlaps src. The assembly's branches and addresses are independent of src
// contents. This wrapper branches on the public success/failure result.
func Decode(dst, src []byte) (int, error) {
	capacity := DecodedLenMax(len(src))
	if len(dst) < capacity {
		panic("vb64: Decode destination too short")
	}
	checkDisjoint(dst[:capacity], src)
	n := C.vb64_decode(bytePtr(dst), bytePtr(src), C.size_t(len(src)))
	if n < 0 {
		return 0, ErrInvalid
	}
	return int(n), nil
}

// DecodeString strictly decodes s.
func DecodeString(s string) ([]byte, error) {
	dst := make([]byte, DecodedLenMax(len(s)))
	src := unsafe.Slice(unsafe.StringData(s), len(s))
	n, err := Decode(dst, src)
	if err != nil {
		return nil, err
	}
	return dst[:n], nil
}

// Impl names the implementation selected at runtime, such as "aarch64-neon".
func Impl() string { return C.GoString(C.vb64_impl()) }

func bytePtr(b []byte) *C.uint8_t {
	return (*C.uint8_t)(unsafe.Pointer(unsafe.SliceData(b)))
}

func checkDisjoint(a, b []byte) {
	if len(a) == 0 || len(b) == 0 {
		return
	}
	a0 := uintptr(unsafe.Pointer(unsafe.SliceData(a)))
	b0 := uintptr(unsafe.Pointer(unsafe.SliceData(b)))
	if a0 < b0+uintptr(len(b)) && b0 < a0+uintptr(len(a)) {
		panic("vb64: destination overlaps source")
	}
}
