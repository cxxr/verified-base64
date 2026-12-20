import VB64.Arm.Code
import VB64.X86.Code
import VB64.Arm32.Code
import VB64.X86_32.Code
import VB64.Wasm.Code

/-! The programs that `Emit.lean` prints, by symbol name. -/

namespace VB64

/-- Each routine with the standard alphabet and padding, then its unpadded
    counterpart with the URL-safe alphabet. -/
def bothForms {P : Type} (fs : List (String × (Alphabet → P) × (Alphabet → P))) : List (String × P) :=
  fs.map (fun (name, std, _) => (s!"vb64_{name}", std .std)) ++
    fs.map (fun (name, _, raw) => (s!"vb64url_{name}", raw .url))

def Arm.routines : List (String × Arm.P) := bothForms [
  ("encode_neon", @Arm.encode, @Arm.encodeRaw),
  ("decode_neon", @Arm.decode, @Arm.decodeRaw),
  ("encode_neon_dit", @Arm.encodeDit, @Arm.encodeRawDit),
  ("decode_neon_dit", @Arm.decodeDit, @Arm.decodeRawDit)]

def X86.routines : List (String × X86.P) := bothForms [
  ("encode_ssse3", @X86.encodeSsse3, @X86.encodeRawSsse3),
  ("decode_ssse3", @X86.decodeSsse3, @X86.decodeRawSsse3),
  ("encode_x64", @X86.encodeScalar, @X86.encodeRawScalar),
  ("decode_x64", @X86.decodeScalar, @X86.decodeRawScalar),
  ("encode_avx2", @X86.encodeAvx2, @X86.encodeRawAvx2),
  ("decode_avx2", @X86.decodeAvx2, @X86.decodeRawAvx2)]

def Arm32.routines : List (String × Arm32.P) := bothForms [
  ("encode_armv7_neon", @Arm32.encode, @Arm32.encodeRaw),
  ("decode_armv7_neon", @Arm32.decode, @Arm32.decodeRaw)]

def X86_32.routines : List (String × X86_32.P) := bothForms [
  ("encode_i686_ssse3", @X86_32.encodeSsse3, @X86_32.encodeRawSsse3),
  ("decode_i686_ssse3", @X86_32.decodeSsse3, @X86_32.decodeRawSsse3),
  ("encode_i686", @X86_32.encodeScalar, @X86_32.encodeRawScalar),
  ("decode_i686", @X86_32.decodeScalar, @X86_32.decodeRawScalar)]

/-- Two modules: `std` and `url`. -/
def Wasm.modules : List (String × List (String × Wasm.P)) :=
  [("std", [("encode", @Wasm.encode .std), ("decode", @Wasm.decode .std)]),
   ("url", [("encode", @Wasm.encodeRaw .url), ("decode", @Wasm.decodeRaw .url)])]

end VB64
