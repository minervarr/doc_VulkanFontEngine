/-! # FixedAccum: fixed-point area accumulation and resolve (task L2)

Mathematical MODEL on `Int`/`Nat` of `core/area_raster.hh` (`areaAccumulateEdge`, `areaResolveRow`,
`areaResolveRow16`) and of the GPU twins `shaders_src/glyph_area.slang` (`InterlockedAdd`, line 51) and
`shaders_src/glyph_resolve.slang` (lines 43-60). `kAreaShift = 16` (core/area_raster.hh:58).

What Lean proves is the model. The float -> int rounding of each contribution (area_raster.hh:159),
the geometry that produces the contributions, and the SSE2 fast path are NOT modelled; they are
covered by the engine tests (`area_raster_test`, `vfe_glyph_raster_test`, `vfe_baker_check`, the
`bake_bench` hashes). -/
namespace VfeProofs.FixedAccum

/-- `kAreaShift` (core/area_raster.hh:58). -/
def kAreaShift : Nat := 16

/-- Coverage of a running sum `s` scaled to `0..M`: model of
`(v * M + (1 << (kAreaShift-1))) >> kAreaShift` with `v = |s|` (area_raster.hh:210-212, 246-247,
glyph_resolve.slang:54-55), written as natural-number floor division (equal to the arithmetic shift
for non-negative operands), before the clamp. -/
def cov (M sh v : Nat) : Nat := (v * M + 2 ^ (sh - 1)) / 2 ^ sh

/-- Coverage with the clamp `if (k > M) k = M` (area_raster.hh:213, 248). -/
def covC (M sh v : Nat) : Nat := min (cov M sh v) M

/-! ## (1) Order independence -/

/-- Value of a cell after adding a list of integer contributions (`row[xi] += q`,
area_raster.hh:159; `InterlockedAdd`, glyph_area.slang:51). -/
def cell (l : List Int) : Int := l.sum

/-- Models: the order in which edges (or GPU threads) add into one accumulator cell does not matter.
Covered gap: float rounding of each term is done before the add, per term, so it is order free too;
`vfe_baker_check` / `bake_bench` hashes check the real GPU/CPU result. -/
theorem cell_perm {l₁ l₂ : List Int} (h : l₁.Perm l₂) : cell l₁ = cell l₂ := by
  unfold cell
  induction h with
  | nil => rfl
  | cons a _ ih => simp only [List.sum_cons, ih]
  | swap a b l => simp only [List.sum_cons]; omega
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

/-- Prefix (running) sums along a row of cell values (`sum += a`, area_raster.hh:208). -/
def runSum : Int → List Int → List Int
  | _, [] => []
  | s, a :: t => (s + a) :: runSum (s + a) t

/-- Resolve of a row of cells (each a list of contributions): the coverage for every pixel
(models `areaResolveRow`, area_raster.hh:199-236, without the skip-zero shortcut). -/
def resolve (M sh : Nat) (row : List (List Int)) : List Nat :=
  (runSum 0 (row.map cell)).map (fun s => covC M sh s.natAbs)

/-- Cell-wise permutation of two rows of contributions. -/
inductive RowPerm : List (List Int) → List (List Int) → Prop
  | nil : RowPerm [] []
  | cons {a b : List Int} {r s : List (List Int)} : a.Perm b → RowPerm r s → RowPerm (a :: r) (b :: s)

theorem runSum_congr {a b : List Int} (h : a = b) (s : Int) : runSum s a = runSum s b := by
  subst h; rfl

/-- Models: the resolved row depends only on the MULTISET of contributions of each cell: permuting
the contributions inside each cell (any thread order) gives the identical row. Gap: the shader and
C++ run the identical integer adds; `bake_bench` hashes and `vfe_baker_check` compare them. -/
theorem resolve_perm (M sh : Nat) :
    ∀ {r₁ r₂ : List (List Int)}, RowPerm r₁ r₂ → resolve M sh r₁ = resolve M sh r₂ := by
  intro r₁ r₂ h
  have : r₁.map cell = r₂.map cell := by
    induction h with
    | nil => rfl
    | cons hp _ ih => simp only [List.map_cons, cell_perm hp, ih]
  unfold resolve; rw [this]

/-- The skip-zero shortcut of `areaResolveRow` (recompute only when `a ≠ 0`, area_raster.hh:207-215)
as a state machine `(sum, c)`. -/
def stepSkip (M sh : Nat) (st : Int × Nat) (a : Int) : Int × Nat :=
  if a ≠ 0 then (st.1 + a, covC M sh (st.1 + a).natAbs) else st

/-- Models: the shortcut stores the same coverage as evaluating every pixel, provided
`c` starts as the coverage of `sum = 0` (comment area_raster.hh:201-203). -/
theorem skip_zero_sound (M sh : Nat) (_h0 : covC M sh 0 = 0) (l : List Int) (s0 : Int) (c0 : Nat)
    (hinv : c0 = covC M sh s0.natAbs) :
    (l.foldl (stepSkip M sh) (s0, c0)).2 = covC M sh (s0 + l.sum).natAbs := by
  induction l generalizing s0 c0 with
  | nil => simp [hinv]
  | cons a t ih =>
    simp only [List.foldl_cons, List.sum_cons]
    have : stepSkip M sh (s0, c0) a = (s0 + a, covC M sh (s0 + a).natAbs) := by
      unfold stepSkip
      by_cases ha : a = 0
      · subst ha; simp [hinv]
      · simp [ha]
    rw [this, ih _ _ rfl, Int.add_assoc]

/-! ## (2) Shape of the resolve formula -/

/-- Monotone in `|s|`. -/
theorem cov_mono (M sh : Nat) {v w : Nat} (h : v ≤ w) : cov M sh v ≤ cov M sh w := by
  unfold cov
  exact Nat.div_le_div_right (by have := Nat.mul_le_mul_right M h; omega)

theorem covC_mono (M sh : Nat) {v w : Nat} (h : v ≤ w) : covC M sh v ≤ covC M sh w := by
  unfold covC; exact by have := cov_mono M sh h; omega

/-- `s = 0` gives coverage 0 (needs the half-unit to be below one unit, `sh ≥ 1`). -/
theorem cov_zero (M sh : Nat) (hsh : 1 ≤ sh) : cov M sh 0 = 0 := by
  unfold cov
  apply Nat.div_eq_of_lt
  have : 2 ^ (sh - 1) < 2 ^ sh := Nat.pow_lt_pow_right (by omega) (by omega)
  simpa using this

/-- A fully covered pixel `|s| = 2^sh` gives exactly `M` (255 for 8 bit, 65535 for 16 bit). -/
theorem cov_full (M sh : Nat) (hsh : 1 ≤ sh) : cov M sh (2 ^ sh) = M := by
  unfold cov
  have hlt : 2 ^ (sh - 1) < 2 ^ sh := Nat.pow_lt_pow_right (by omega) (by omega)
  have hpos : 0 < 2 ^ sh := Nat.two_pow_pos _
  rw [Nat.mul_add_div hpos, Nat.div_eq_of_lt hlt]; simp

/-- `|s| ≤ 2^sh → k ≤ M`, even before the clamp. -/
theorem cov_le (M sh : Nat) (hsh : 1 ≤ sh) {v : Nat} (h : v ≤ 2 ^ sh) : cov M sh v ≤ M := by
  have := cov_mono M sh h
  rw [cov_full M sh hsh] at this; exact this

/-- Model of `areaResolveRow` (8 bit) at the engine constants. -/
theorem cov8_zero : covC 255 kAreaShift 0 = 0 := by decide
theorem cov8_full : covC 255 kAreaShift (2 ^ kAreaShift) = 255 := by
  unfold covC; rw [cov_full _ _ (by decide)]; decide
theorem cov8_le {v : Nat} (h : v ≤ 2 ^ kAreaShift) : cov 255 kAreaShift v ≤ 255 :=
  cov_le _ _ (by decide) h
theorem cov16_full : covC 65535 kAreaShift (2 ^ kAreaShift) = 65535 := by
  unfold covC; rw [cov_full _ _ (by decide)]; decide

/-! ## (3) No-overflow bounds -/

/-- int32 range. -/
def i32max : Int := 2 ^ 31 - 1

/-- The largest `|s|` for which the 8 bit product `v*255 + 2^15` fits in int32:
`B = 8421375`  (= 128.49 * 2^16, i.e. 128 fully covered layers plus a bit). -/
def B : Nat := 8421375

/-- Models `const int32_t v = |sum|; int32_t k = (v * 255 + (1 << 15)) >> 16`
(area_raster.hh:210-212) and the same expression in glyph_resolve.slang:54-55.
CONDITIONAL: `|s| ≤ B` implies the int32 expression does not overflow. -/
theorem no_overflow8 (s : Int) (h : s.natAbs ≤ B) :
    (s.natAbs : Int) * 255 + 2 ^ (kAreaShift - 1) ≤ i32max := by
  unfold B at h; unfold i32max kAreaShift; omega

/-- B is EXACT: one more unit overflows (`8421376*255 + 32768 = 2^31`). -/
theorem overflow8_at_B_succ : ((B + 1 : Nat) : Int) * 255 + 2 ^ (kAreaShift - 1) > i32max := by
  unfold B i32max kAreaShift; decide

/-- FINDING (model level): `n` fully overlapped layers (`|s| = n * 2^16`) are safe up to 128 and
overflow from 129 layers. -/
theorem layers128_ok : (128 * 2 ^ kAreaShift : Nat) ≤ B := by unfold B kAreaShift; decide
theorem layers129_overflow :
    ((129 * 2 ^ kAreaShift : Nat) : Int) * 255 + 2 ^ (kAreaShift - 1) > i32max := by
  unfold i32max kAreaShift; decide

/-- If the nonzero-winding union keeps `|s| ≤ 2^16` (coverage ≤ 1.0), there is no overflow and
`k ≤ 255` (a fortiori, `2^16 ≤ B`). -/
theorem union_case_safe (s : Int) (h : s.natAbs ≤ 2 ^ kAreaShift) :
    (s.natAbs : Int) * 255 + 2 ^ (kAreaShift - 1) ≤ i32max ∧ cov 255 kAreaShift s.natAbs ≤ 255 := by
  refine ⟨?_, cov8_le h⟩
  unfold i32max kAreaShift at *; omega

/-- 16 bit version: `v` is an `int64` (area_raster.hh:246). Since the sum is an int32,
`|s| ≤ 2^31`, and `v*65535 + 2^15` stays below `2^63 - 1`: no overflow for ANY int32 sum
(the only thing the model leaves out is the int32 wrap of `sum += a` itself). -/
theorem no_overflow16 (s : Int) (h : s.natAbs ≤ 2 ^ 31) :
    (s.natAbs : Int) * 65535 + 2 ^ (kAreaShift - 1) ≤ 2 ^ 63 - 1 := by
  unfold kAreaShift
  have : (s.natAbs : Int) ≤ 2 ^ 31 := by exact_mod_cast h
  omega

end VfeProofs.FixedAccum

#print axioms VfeProofs.FixedAccum.cell_perm
#print axioms VfeProofs.FixedAccum.resolve_perm
#print axioms VfeProofs.FixedAccum.skip_zero_sound
#print axioms VfeProofs.FixedAccum.cov_mono
#print axioms VfeProofs.FixedAccum.cov_full
#print axioms VfeProofs.FixedAccum.no_overflow8
#print axioms VfeProofs.FixedAccum.overflow8_at_B_succ
#print axioms VfeProofs.FixedAccum.layers129_overflow
#print axioms VfeProofs.FixedAccum.no_overflow16
