package vb64

import (
	"bytes"
	"encoding/base64"
	"math"
	"math/rand"
	"testing"
)

var (
	std = base64.StdEncoding.Strict()
	url = base64.RawURLEncoding.Strict()
)

func TestEncodedLenLimits(t *testing.T) {
	const limit = (math.MaxInt / 4) * 3
	if got := EncodedLen(limit); got != math.MaxInt-3 {
		t.Fatalf("largest input returned %d", got)
	}
	for _, n := range []int{-1, limit + 1, math.MaxInt - 1, math.MaxInt} {
		mustPanic(t, "EncodedLen", func() { EncodedLen(n) })
		mustPanic(t, "EncodedURLLen", func() { EncodedURLLen(n) })
	}
}

func mustPanic(t *testing.T, what string, f func()) {
	t.Helper()
	defer func() {
		if recover() == nil {
			t.Errorf("%s did not panic", what)
		}
	}()
	f()
}

func TestVectors(t *testing.T) {
	for _, v := range []struct{ in, out string }{
		{"", ""}, {"f", "Zg=="}, {"fo", "Zm8="}, {"foo", "Zm9v"},
		{"foob", "Zm9vYg=="}, {"fooba", "Zm9vYmE="}, {"foobar", "Zm9vYmFy"},
	} {
		if got := EncodeToString([]byte(v.in)); got != v.out {
			t.Errorf("Encode(%q) = %q, want %q", v.in, got, v.out)
		}
		got, err := DecodeString(v.out)
		if err != nil || string(got) != v.in {
			t.Errorf("Decode(%q) = %q, %v, want %q", v.out, got, err, v.in)
		}
	}
}

func TestRejects(t *testing.T) {
	for _, s := range []string{"Zg", "Zh==", "Zm9=", "Zg=a", "Z===", "Zm9v\n", "Zm 9", "Zm9v====", "=Zm9", "Zg==Zg=="} {
		if _, err := DecodeString(s); err != ErrInvalid {
			t.Errorf("Decode(%q) err = %v, want ErrInvalid", s, err)
		}
	}
}

func TestURLLengths(t *testing.T) {
	for n := 0; n < 1000; n++ {
		if got, want := EncodedURLLen(n), url.EncodedLen(n); got != want {
			t.Fatalf("EncodedURLLen(%d) = %d, want %d", n, got, want)
		}
		if got, want := DecodedURLLen(n), url.DecodedLen(n); got != want {
			t.Fatalf("DecodedURLLen(%d) = %d, want %d", n, got, want)
		}
	}
	const limit = (math.MaxInt / 4) * 3
	if got := EncodedURLLen(limit); got != math.MaxInt-3 {
		t.Fatalf("largest input returned %d", got)
	}
}

func TestURLRejects(t *testing.T) {
	for _, s := range []string{"Z", "Zg==", "Zm8=", "Zh", "Zm9", "Zm9vZ", "+/+/", "Zm9v\n", "Zm 9", "Zm9v="} {
		if _, err := DecodeURLString(s); err != ErrInvalid {
			t.Errorf("DecodeURL(%q) err = %v, want ErrInvalid", s, err)
		}
	}
}

func TestURLRandomAgainstStdlib(t *testing.T) {
	r := rand.New(rand.NewSource(2))
	for i := 0; i < 20000; i++ {
		src := make([]byte, r.Intn(300))
		r.Read(src)
		enc := EncodeURLToString(src)
		if want := url.EncodeToString(src); enc != want {
			t.Fatalf("EncodeURL(%x) = %q, want %q", src, enc, want)
		}
		dec, err := DecodeURLString(enc)
		if err != nil || !bytes.Equal(dec, src) {
			t.Fatalf("DecodeURL(%q) = %x, %v, want %x", enc, dec, err, src)
		}
		if len(enc) > 0 {
			b := []byte(enc)
			b[r.Intn(len(b))] = byte(r.Intn(256))
			checkURLMatchesStdlib(t, b)
		}
	}
}

func FuzzDecodeURL(f *testing.F) {
	for _, s := range []string{"", "Zg", "-_-_", "Zh", "Zg==", "Zm9v\r\n"} {
		f.Add([]byte(s))
	}
	f.Fuzz(checkURLMatchesStdlib)
}

func checkURLMatchesStdlib(t *testing.T, src []byte) {
	got, err := DecodeURLString(string(src))
	checkAgainst(t, url, src, got, err)
}

func TestRandomAgainstStdlib(t *testing.T) {
	r := rand.New(rand.NewSource(1))
	for i := 0; i < 20000; i++ {
		src := make([]byte, r.Intn(300))
		r.Read(src)
		enc := EncodeToString(src)
		if want := std.EncodeToString(src); enc != want {
			t.Fatalf("Encode(%x) = %q, want %q", src, enc, want)
		}
		dec, err := DecodeString(enc)
		if err != nil || !bytes.Equal(dec, src) {
			t.Fatalf("Decode(%q) = %x, %v, want %x", enc, dec, err, src)
		}
		if len(enc) > 0 {
			b := []byte(enc)
			b[r.Intn(len(b))] = byte(r.Intn(256))
			checkDecodeMatchesStdlib(t, b)
		}
	}
}

func FuzzDecode(f *testing.F) {
	for _, s := range []string{"", "Zg==", "Zm9vYmFy", "Zh==", "Zm9v\r\n"} {
		f.Add([]byte(s))
	}
	f.Fuzz(checkDecodeMatchesStdlib)
}

// The stdlib decoder skips '\r' and '\n'; vb64 rejects them, otherwise the two
// strict decoders must agree.
func checkDecodeMatchesStdlib(t *testing.T, src []byte) {
	got, err := DecodeString(string(src))
	checkAgainst(t, std, src, got, err)
}

func checkAgainst(t *testing.T, ref *base64.Encoding, src, got []byte, err error) {
	if bytes.ContainsAny(src, "\r\n") {
		if err == nil {
			t.Fatalf("Decode(%q) accepted a newline", src)
		}
		return
	}
	want, wantErr := ref.DecodeString(string(src))
	if (err != nil) != (wantErr != nil) || (err == nil && !bytes.Equal(got, want)) {
		t.Fatalf("Decode(%q) = %x, %v; stdlib %x, %v", src, got, err, want, wantErr)
	}
}

// The C functions trust the caller about both buffers, so the wrappers check them.
func TestBufferChecks(t *testing.T) {
	decode := func(f func(dst, src []byte) (int, error)) func(dst, src []byte) {
		return func(dst, src []byte) {
			if _, err := f(dst, src); err != nil {
				t.Error(err)
			}
		}
	}
	for _, c := range []struct {
		name string
		call func(dst, src []byte)
		src  string
		need int
	}{
		{"Encode", func(dst, src []byte) { Encode(dst, src) }, "foob", 8},
		{"EncodeURL", func(dst, src []byte) { EncodeURL(dst, src) }, "foob", 6},
		{"Decode", decode(Decode), "Zm9vYg==", 6},
		{"DecodeURL", decode(DecodeURL), "Zm9vYg", 4},
	} {
		n := len(c.src)
		// The source sits in the middle, with exactly enough room on both sides.
		buf := make([]byte, c.need+n+c.need)
		src := buf[c.need : c.need+n]
		copy(src, c.src)
		c.call(buf[:c.need], src)
		c.call(buf[c.need+n:], src)
		if string(src) != c.src {
			t.Errorf("%s changed its source", c.name)
		}
		mustPanic(t, c.name+" with a short destination", func() { c.call(make([]byte, c.need-1), src) })
		mustPanic(t, c.name+" with an end that overlaps", func() { c.call(buf[1:c.need+1], src) })
		mustPanic(t, c.name+" with a start that overlaps", func() { c.call(buf[c.need+n-1:], src) })
		mustPanic(t, c.name+" in place", func() { c.call(buf[c.need:], src) })
	}
}

func TestImpl(t *testing.T) { t.Log(Impl()) }

func benchSizes(b *testing.B, f func(dst, src []byte)) {
	for _, n := range []int{16, 256, 4096, 1 << 20} {
		src := make([]byte, n)
		rand.Read(src)
		dst := make([]byte, EncodedLen(n))
		b.Run(byteSize(n), func(b *testing.B) {
			b.SetBytes(int64(n))
			for i := 0; i < b.N; i++ {
				f(dst, src)
			}
		})
	}
}

func byteSize(n int) string {
	switch {
	case n >= 1<<20:
		return "1MiB"
	case n >= 1<<10:
		return "4KiB"
	}
	return map[int]string{16: "16B", 256: "256B"}[n]
}

func BenchmarkEncode(b *testing.B)       { benchSizes(b, func(d, s []byte) { Encode(d, s) }) }
func BenchmarkEncodeStdlib(b *testing.B) { benchSizes(b, func(d, s []byte) { std.Encode(d, s) }) }

func benchDecode(b *testing.B, dec func(dst, src []byte)) {
	for _, n := range []int{16, 256, 4096, 1 << 20} {
		raw := make([]byte, n)
		rand.Read(raw)
		src := []byte(std.EncodeToString(raw))
		dst := make([]byte, DecodedLenMax(len(src)))
		b.Run(byteSize(n), func(b *testing.B) {
			b.SetBytes(int64(len(src)))
			for i := 0; i < b.N; i++ {
				dec(dst, src)
			}
		})
	}
}

func BenchmarkDecode(b *testing.B) { benchDecode(b, func(d, s []byte) { Decode(d, s) }) }
func BenchmarkDecodeStdlib(b *testing.B) {
	benchDecode(b, func(d, s []byte) { std.Decode(d, s) })
}
