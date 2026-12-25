/-! # Cell key (core/cell_key.hh)

Mathematical MODEL of the raster-cache cell key `(style, sizePx, phase, codepoint) -> uint64`
on `Nat` (a uint64 is a `Nat < 2^64`; shifts are `* 2^s` and `/ 2^s`, masks are `% 2^w`).
Lean proves the model, not the C++; the gap (that the C++ really has these widths and
shifts, that `uint64_t` shifts do not overflow) is covered by the `static_assert`s in
core/cell_key.hh:76-85 and 117-150 and by core/tests/cell_key_test.cc ([1], [2], [3], [3b]).
-/
namespace VfeProofs.CellKey

/-- core/cell_key.hh:62-65 (`kCpBits`, `kSizeBits`, `kStyleBits`, `kPhaseBits`). -/
def cpBits : Nat := 21
def sizeBits : Nat := 13
def styleBits : Nat := 3
def phaseBits : Nat := 4

/-- core/cell_key.hh:67-70: every shift is DERIVED from the widths before it. -/
def cpShift : Nat := 0
def sizeShift : Nat := cpShift + cpBits
def styleShift : Nat := sizeShift + sizeBits
def phaseShift : Nat := styleShift + styleBits

/-- core/cell_key.hh:25-27, 36 (`kMaxCodepoint`, `kMaxCellPx`), :60 (`kPhaseCount`),
core/text_font.hh:31 (`kFontStyleCount`). -/
def maxCodepoint : Nat := 0x10FFFF
def maxCellPx : Nat := 512
def phaseCount : Nat := 8
def fontStyleCount : Nat := 4

/-- A cell key's fields (core/cell_key.hh `CellFields`). -/
structure Fields where
  style : Nat
  sizePx : Nat
  cp : Nat
  phase : Nat
  deriving DecidableEq, Repr

/-- Models `encodeCell` (core/cell_key.hh:100-105): each field is masked (`% 2^w`) and shifted. -/
def encode (f : Fields) : Nat :=
  (f.phase % 2 ^ phaseBits) * 2 ^ phaseShift + (f.style % 2 ^ styleBits) * 2 ^ styleShift
    + (f.sizePx % 2 ^ sizeBits) * 2 ^ sizeShift + (f.cp % 2 ^ cpBits) * 2 ^ cpShift

/-- Models `decodeCell` (core/cell_key.hh:107-114): shift right, then mask. -/
def decode (k : Nat) : Fields where
  style := k / 2 ^ styleShift % 2 ^ styleBits
  sizePx := k / 2 ^ sizeShift % 2 ^ sizeBits
  cp := k / 2 ^ cpShift % 2 ^ cpBits
  phase := k / 2 ^ phaseShift % 2 ^ phaseBits

/-- In-range keys. `phase < 16` is the field's own capacity (`kPhaseBits = 4`, header comment
"holds up to 16"); the engine only uses `phase < kPhaseCount = 8`, which implies it. -/
structure InRange (f : Fields) : Prop where
  cp : f.cp ≤ maxCodepoint
  size : f.sizePx ≤ maxCellPx
  phase : f.phase < phaseCount
  style : f.style < fontStyleCount

/-- (3) The fields fit in 64 bits (static_assert at core/cell_key.hh:76). -/
theorem fields_fit : phaseShift + phaseBits ≤ 64 := by decide

/-- (3) The derived shifts are exactly the sums of the widths before each field
(so the fields are laid out contiguously, in disjoint bit intervals). -/
theorem shifts_are_prefix_sums :
    cpShift = 0 ∧ sizeShift = cpBits ∧ styleShift = cpBits + sizeBits ∧
    phaseShift = cpBits + sizeBits + styleBits := by decide

/-- (3) The four bit intervals `[shift, shift+width)` are pairwise disjoint (each ends where
the next begins) and the concrete values are 0, 21, 34, 37 with total 41 bits. -/
theorem fields_disjoint :
    cpShift + cpBits ≤ sizeShift ∧ sizeShift + sizeBits ≤ styleShift ∧
    styleShift + styleBits ≤ phaseShift ∧
    (cpShift, sizeShift, styleShift, phaseShift) = (0, 21, 34, 37) ∧
    phaseShift + phaseBits = 41 := by decide

/-- (3) Field capacities cover the ranges (static_asserts core/cell_key.hh:77-84). -/
theorem capacities_cover :
    maxCodepoint < 2 ^ cpBits ∧ maxCellPx < 2 ^ sizeBits ∧
    fontStyleCount ≤ 2 ^ styleBits ∧ phaseCount ≤ 2 ^ phaseBits := by decide

/-- The encoded key is below `2^41`, in particular below `2^64` (a valid `uint64_t`). -/
theorem encode_lt (f : Fields) : encode f < 2 ^ 41 := by
  simp only [encode, phaseBits, styleBits, sizeBits, cpBits, phaseShift, styleShift, sizeShift,
    cpShift]
  omega

/-- (1) Round trip: `decode (encode f) = f` for every in-range key. Models the static_asserts
at core/cell_key.hh:158-200 and the sweeps of core/tests/cell_key_test.cc [1], [3b]. -/
theorem decode_encode (f : Fields) (h : InRange f) : decode (encode f) = f := by
  obtain ⟨s, z, c, p⟩ := f
  obtain ⟨h1, h2, h3, h4⟩ := h
  simp only [maxCodepoint, maxCellPx, phaseCount, fontStyleCount] at h1 h2 h3 h4
  simp only [decode, encode, phaseBits, styleBits, sizeBits, cpBits, phaseShift, styleShift,
    sizeShift, cpShift]
  have : s < 4 := h4
  have : z < 8192 := by omega
  have : c < 2097152 := by omega
  have : p < 16 := by omega
  simp only [Fields.mk.injEq]
  omega

/-- (2) `encode` is injective on in-range keys (core/tests/cell_key_test.cc [3], [3b]). -/
theorem encode_injective (f g : Fields) (hf : InRange f) (hg : InRange g)
    (h : encode f = encode g) : f = g := by
  have := decode_encode f hf
  rw [h, decode_encode g hg] at this
  exact this.symm

/-- Without the in-range hypothesis the statement is FALSE, which is why the header says
"callers must not rely on masking": a too-wide field is truncated, e.g. size 8192 aliases 0. -/
theorem out_of_range_aliases :
    encode ⟨0, 8192, 0, 0⟩ = encode ⟨0, 0, 0, 0⟩ := by decide

/-! ## The OLD, broken packing (core/cell_key.hh:11-22, the header comment)

`style << 56 | sizePx << 32 | codepoint`, size decoded with `(k >> 32) & 0xFFFFFFFF`. -/

/-- Old encoder (header comment, line 11). -/
def oldEncode (style sizePx cp : Nat) : Nat := style * 2 ^ 56 + sizePx * 2 ^ 32 + cp

/-- Old size decoder: `(k >> 32) & 0xFFFFFFFF` (header comment, line 13). The 32-bit field
starting at bit 32 reaches bit 63 and so contains the style byte at bit 56. -/
def oldDecodeSize (k : Nat) : Nat := k / 2 ^ 32 % 2 ^ 32

/-- (4) The old bug is real: a 37 px, style-3 (kFontStyleCount - 1), codepoint 'A' cell is
decoded as `37 + 3 * 2^24 = 50331685` pixels, exactly the number quoted in the header. The
inputs are in range (style < 4, size <= 512, cp <= 0x10FFFF). -/
theorem old_size_decode_wrong :
    oldDecodeSize (oldEncode 3 37 0x41) = 50331685 ∧ oldDecodeSize (oldEncode 3 37 0x41) ≠ 37 := by
  decide

/-- (4) General form: for ANY in-range size and style the old decoder returns
`sizePx + style * 2^24`, so it is correct only for style 0 (Roman). -/
theorem old_size_decode_formula (style sizePx cp : Nat) (hz : sizePx ≤ 512)
    (hs : style < 4) (hc : cp ≤ 0x10FFFF) :
    oldDecodeSize (oldEncode style sizePx cp) = sizePx + style * 2 ^ 24 := by
  unfold oldDecodeSize oldEncode
  omega

/-- (4) Hence every non-Roman in-range cell fails to round-trip under the old packing. -/
theorem old_not_roundtrip (style sizePx cp : Nat) (hz : sizePx ≤ 512)
    (hs : 0 < style ∧ style < 4) (hc : cp ≤ 0x10FFFF) :
    oldDecodeSize (oldEncode style sizePx cp) ≠ sizePx := by
  rw [old_size_decode_formula style sizePx cp hz hs.2 hc]
  omega

end VfeProofs.CellKey

#print axioms VfeProofs.CellKey.fields_fit
#print axioms VfeProofs.CellKey.shifts_are_prefix_sums
#print axioms VfeProofs.CellKey.fields_disjoint
#print axioms VfeProofs.CellKey.capacities_cover
#print axioms VfeProofs.CellKey.encode_lt
#print axioms VfeProofs.CellKey.decode_encode
#print axioms VfeProofs.CellKey.encode_injective
#print axioms VfeProofs.CellKey.out_of_range_aliases
#print axioms VfeProofs.CellKey.old_size_decode_wrong
#print axioms VfeProofs.CellKey.old_size_decode_formula
#print axioms VfeProofs.CellKey.old_not_roundtrip
