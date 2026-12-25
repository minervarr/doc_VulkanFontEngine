/-! # L3 — T13 A/B proof: row resolve that skips zeros, and integer floor/ceil

WHAT IS PROVED (a MATHEMATICAL MODEL, not the C++):

1. `resolveA` (version A, the plain row resolve) and `resolveB` (version B, the T13
   skip-zeros resolve, including the 16-pixel SSE2 block structure) return the SAME
   list for every row and every width.
2. `floorI` / `ceilI` (the T13 replacement of `std::floor`/`std::ceil`) equal the
   mathematical floor/ceil, on the range where the C++ is defined.

C++ MODELLED
* OLD (version A): `areaResolveRow` in `core/area_raster.hh` at commit `9fa258c^`
  (parent of T13; loop `sum += accRow[x]; v = |sum|; c = min(255, (v*255 + 2^15) >> 16)`;
  `out[x] = c` for every x).  `git show 9fa258c^:core/area_raster.hh`.
* NEW (version B): same function at commit `9fa258c` (T13), still current at
  `core/area_raster.hh:199-234`: `step` only recomputes when the delta `a != 0`;
  the SSE2 loop (`x + 16 <= w`) tests 16 deltas at once, stores 16 copies of `c` when all
  are zero, else steps the 16 one by one; a scalar tail handles the rest.
* floor/ceil: `areaFloorI`/`areaCeilI`, `core/area_raster.hh:75-76` (new in `9fa258c`,
  replacing `(int)std::floor(v)` / `(int)std::ceil(v)`).

WHAT COVERS THE GAP (what Lean does NOT prove)
* Lean works over unbounded `Int`.  The C++ uses `int32_t sum` (signed overflow is UB) and
  `v * 255` in int32; they are safe only while `|sum| * 255 < 2^31`, i.e. `|sum| < 8421504`
  (about 128 pixel-areas at 1.0 = 2^16).  This bound is NOT proved here; it is the same for A
  and B (both do the same arithmetic), so it does not affect A = B.
* The SSE2 test `movemask(cmpeq(or(a0..a3), 0)) == 0xFFFF` is modelled directly as
  "all 16 deltas are 0" (the OR of four vectors is zero iff every lane is zero; not proved).
* `uint8_t(k)` is the identity because `0 <= k <= 255`; not modelled.
* IEEE-754 `float` rounding is OUT OF SCOPE.  Floor/ceil are modelled on exact dyadic
  rationals `m / D` (`D = 2^k > 0`), the exact value of a finite float.  The C++ also needs
  `(float)i` to be exact (true when `|i| <= 2^24`, since cell coordinates are bounded by
  `kMaxRenderPx`) and `(int)v` defined (`|v| < 2^31`).
* End-to-end, the test is `tools/bake_bench`: FNV hashes of every output byte (319 code
  points x 3 phases x 4 sizes, two fonts) in `docs/baseline/bake_T13_before.txt` and
  `docs/baseline/bake_T13_after.txt` are EQUAL (NewCM `48a2396964acb4ed`,
  Inter `a022b8a4a164f0ae`), plus `ctest` 18/18.
* (c) "no zero-fill of the coverage": not modelled; it is the observation that every output
  byte is written by the resolve (`resolveB` length = input length, `resolveB_length`).
-/
namespace VfeProofs.ResolveRow

/-- Fixed-point shift: `kAreaShift = 16` (`core/area_raster.hh:58`). -/
def one : Int := 65536

/-- Coverage of a running sum: `min 255 ((|sum| * 255 + 2^15) >> 16)`.
For a non-negative numerator `>>16` is floor division by 65536. -/
def cov (s : Int) : Int := min 255 (((Int.natAbs s : Int) * 255 + 32768) / one)

/-! ## Version A: plain row resolve (pre-T13) -/

/-- Running sum `s`; every cell is added and a coverage is emitted for every pixel. -/
def resolveA (s : Int) : List Int → List Int
  | [] => []
  | a :: as => let s' := s + a; cov s' :: resolveA s' as

/-! ## Version B: skip zeros (T13) -/

/-- State `(sum, c)`; `c` is the last stored coverage (C++ `c`, initially 0 = `cov 0`). -/
abbrev St := Int × Int

/-- C++ lambda `step`: recompute only when the delta is non-zero. -/
def step (st : St) (a : Int) : St :=
  if a ≠ 0 then (st.1 + a, cov (st.1 + a)) else st

/-- Scalar loop: `step(accRow[x]); out[x] = c`. Returns final state and output. -/
def scalar : St → List Int → St × List Int
  | st, [] => (st, [])
  | st, a :: as =>
    let st' := step st a
    let r := scalar st' as
    (r.1, st'.2 :: r.2)

/-- The SSE2 16-pixel loop: with fuel `n` (= `w / 16` in the C++). A block of 16 deltas that
are all zero stores 16 copies of `c`; otherwise it falls back to the scalar step. -/
def blocks : Nat → St → List Int → List Int
  | 0, st, l => (scalar st l).2
  | n + 1, st, l =>
    if 16 ≤ l.length then
      if (l.take 16).all (· == 0) then
        List.replicate 16 st.2 ++ blocks n st (l.drop 16)
      else
        let r := scalar st (l.take 16)
        r.2 ++ blocks n r.1 (l.drop 16)
    else (scalar st l).2

/-- Version B on a row of `w = l.length` cells: sum 0, `c = 0`, `w / 16` blocks, scalar tail. -/
def resolveB (l : List Int) : List Int := blocks (l.length / 16) (0, 0) l

/-! ## Lemmas -/

theorem cov_zero : cov 0 = 0 := by decide

/-- `resolveA` splits over append, threading the sum. -/
theorem resolveA_append (s : Int) (l1 l2 : List Int) :
    resolveA s (l1 ++ l2) = resolveA s l1 ++ resolveA (s + l1.sum) l2 := by
  induction l1 generalizing s with
  | nil => simp [resolveA]
  | cons a as ih =>
    simp only [List.cons_append, resolveA, List.sum_cons, ih]
    have : s + a + as.sum = s + (a + as.sum) := by omega
    rw [this]

/-- A block of zeros leaves the sum and repeats the coverage. -/
theorem resolveA_zeros (s : Int) (l : List Int) (h : l.all (· == 0) = true) :
    resolveA s l = List.replicate l.length (cov s) ∧ l.sum = 0 := by
  induction l with
  | nil => simp [resolveA]
  | cons a as ih =>
    simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨ha, has⟩ := h
    obtain ⟨ih1, ih2⟩ := ih has
    subst ha
    simp [resolveA, ih1, ih2, List.replicate_succ]

/-- Scalar loop = version A, given the invariant `c = cov sum`; the final state keeps it. -/
theorem scalar_eq (l : List Int) : ∀ (st : St), st.2 = cov st.1 →
    (scalar st l).2 = resolveA st.1 l ∧
    (scalar st l).1 = (st.1 + l.sum, cov (st.1 + l.sum)) := by
  induction l with
  | nil =>
    intro st h
    obtain ⟨s, c⟩ := st
    simp only at h
    simp [scalar, resolveA, h]
  | cons a as ih =>
    intro st h
    obtain ⟨s, c⟩ := st
    simp only at h
    by_cases ha : a = 0
    · subst ha
      have h' : (step (s, c) 0) = (s, c) := by simp [step]
      have := ih (s, c) h
      simp only [scalar, h', resolveA, List.sum_cons]
      simp only at this ⊢
      obtain ⟨i1, i2⟩ := this
      refine ⟨?_, ?_⟩
      · rw [i1, h]; simp
      · rw [i2]; simp
    · have h' : (step (s, c) a) = (s + a, cov (s + a)) := by simp [step, ha]
      have := ih (s + a, cov (s + a)) rfl
      simp only [scalar, h', resolveA, List.sum_cons]
      simp only at this ⊢
      obtain ⟨i1, i2⟩ := this
      refine ⟨?_, ?_⟩
      · rw [i1]
      · rw [i2]; have : s + a + as.sum = s + (a + as.sum) := by omega
        rw [this]

/-- The block loop, for any fuel, is version A. -/
theorem blocks_eq (n : Nat) : ∀ (l : List Int) (st : St), st.2 = cov st.1 →
    blocks n st l = resolveA st.1 l := by
  induction n with
  | zero => intro l st h; simp [blocks, (scalar_eq l st h).1]
  | succ n ih =>
    intro l st h
    unfold blocks
    by_cases hl : 16 ≤ l.length
    · simp only [hl, ↓reduceIte]
      have hsplit : l = l.take 16 ++ l.drop 16 := (List.take_append_drop 16 l).symm
      have hlen : (l.take 16).length = 16 := by simp; omega
      by_cases hz : (l.take 16).all (· == 0) = true
      · simp only [hz, ↓reduceIte]
        obtain ⟨z1, z2⟩ := resolveA_zeros st.1 (l.take 16) hz
        conv => rhs; rw [hsplit, resolveA_append, z1, z2, hlen]
        simp only [Int.add_zero]
        rw [ih _ st h, ← h]
      · simp only [hz]
        obtain ⟨s1, s2⟩ := scalar_eq (l.take 16) st h
        conv => rhs; rw [hsplit, resolveA_append]
        have hinv : (scalar st (l.take 16)).1.2 = cov (scalar st (l.take 16)).1.1 := by
          rw [s2]
        rw [s1, ih (l.drop 16) (scalar st (l.take 16)).1 hinv, s2]
        simp
    · simp only [hl, ↓reduceIte]
      exact (scalar_eq l st h).1

/-! ## Main theorem 1: A = B -/

/-- **T13 resolve equivalence.** For every row of accumulator cells (any length/width, any
integer values, including rows with a non-zero cell after a run of zeros), the skip-zeros
resolve returns exactly the plain resolve. -/
theorem resolveB_eq_resolveA (l : List Int) : resolveB l = resolveA 0 l := by
  unfold resolveB
  exact blocks_eq _ l (0, 0) (by simp [cov_zero])

/-- Item (c): every output pixel is written (no zero-fill needed): same length as input. -/
theorem resolveB_length (l : List Int) : (resolveB l).length = l.length := by
  rw [resolveB_eq_resolveA]
  suffices h : ∀ (s : Int) (l : List Int), (resolveA s l).length = l.length from h 0 l
  intro s l
  induction l generalizing s with
  | nil => simp [resolveA]
  | cons a as ih => simp [resolveA, ih]

/-- The skip is sound exactly because the sum persists across zero cells: the cell AFTER a run
of zeros is added to the OLD sum. A concrete row `[0,0,70000,0,0,-70000,0]` (zeros, an edge, zeros,
an opposite edge, zeros) gives the same result in A and B. -/
example : resolveB [0,0,70000,0,0,-70000,0] = resolveA 0 [0,0,70000,0,0,-70000,0] :=
  resolveB_eq_resolveA _

/-- And the explicit value, so the example is not vacuous (A computed, = B by the theorem). -/
example : resolveA 0 [0,0,70000,0,0,-70000,0] = [0,0,255,255,255,0,0] := by decide

/-! ## Main theorem 2: integer floor / ceil (T13 replacement of libm) -/

/-- C++ `(int)v` with `v = m / D` (D > 0): truncation toward zero. -/
def truncI (m D : Int) : Int := Int.tdiv m D

/-- `areaFloorI`: `i = (int)v; (float)i > v ? i - 1 : i`  (`(float)i > v` is `i*D > m`). -/
def floorI (m D : Int) : Int := let i := truncI m D; if i * D > m then i - 1 else i

/-- `areaCeilI`: `i = (int)v; (float)i < v ? i + 1 : i`. -/
def ceilI (m D : Int) : Int := let i := truncI m D; if i * D < m then i + 1 else i

private theorem trunc_facts (m D : Int) (hD : 0 < D) :
    m = (m / D) * D + m % D ∧ 0 ≤ m % D ∧ m % D < D ∧
      (0 ≤ m → truncI m D = m / D) ∧ (m < 0 → m % D = 0 → truncI m D = m / D) ∧
      (m < 0 → 0 < m % D → truncI m D = m / D + 1) := by
  refine ⟨(by have := Int.emod_def m D; have := Int.mul_comm D (m / D); omega), Int.emod_nonneg _ (by omega),
    Int.emod_lt_of_pos _ hD, ?_, ?_, ?_⟩
  · intro h; unfold truncI; rw [Int.tdiv_eq_ediv_of_nonneg h]
  · intro hm hr
    unfold truncI; rw [Int.tdiv_eq_ediv]
    have : D ∣ m := Int.dvd_of_emod_eq_zero hr
    simp [this]
  · intro hm hr
    unfold truncI; rw [Int.tdiv_eq_ediv]
    have : ¬ D ∣ m := fun hd => by
      have := Int.emod_eq_zero_of_dvd hd; omega
    have hs : D.sign = 1 := Int.sign_eq_one_of_pos hD
    simp [this, hs, show ¬ (0 ≤ m) by omega]

/-- **`floorI` is the mathematical floor**: `floorI m D = m / D`, Lean's `Int.ediv`, which is
floor division for `D > 0` (value `v = m / D` exactly, `D = 2^k`).  Holds for every `m`; the
C++ additionally needs `|v| < 2^31` (so `(int)v` is defined) and an exact `(float)i`, i.e.
`|i| <= 2^24`.  Float rounding is out of scope. -/
theorem floorI_eq (m D : Int) (hD : 0 < D) : floorI m D = m / D := by
  obtain ⟨hm, hr0, hrD, h1, h2, h3⟩ := trunc_facts m D hD
  generalize m / D = q at *
  generalize m % D = r at *
  unfold floorI
  dsimp only
  have e1 : (q + 1) * D = q * D + D := by rw [Int.add_mul, Int.one_mul]
  by_cases hm0 : 0 ≤ m
  · rw [h1 hm0]; split <;> omega
  · have hm0 : m < 0 := by omega
    by_cases hr : r = 0
    · rw [h2 hm0 hr]; split <;> omega
    · rw [h3 hm0 (by omega), e1]; split <;> omega

/-- Floor characterisation: `r * D <= m < (r + 1) * D`. -/
theorem floorI_spec (m D : Int) (hD : 0 < D) :
    floorI m D * D ≤ m ∧ m < (floorI m D + 1) * D := by
  rw [floorI_eq m D hD]
  have hm := Int.emod_def m D
  have hc := Int.mul_comm D (m / D)
  have h0 := Int.emod_nonneg m (show D ≠ 0 by omega)
  have h1 := Int.emod_lt_of_pos m hD
  generalize m / D = q at *
  generalize m % D = r at *
  have e1 : (q + 1) * D = q * D + D := by rw [Int.add_mul, Int.one_mul]
  rw [e1]; omega

/-- **`ceilI` is the mathematical ceiling**: `ceilI m D = m / D` when `D` divides `m`,
else `m / D + 1` (floor plus one unless exact).  Same range caveats as `floorI_eq`. -/
theorem ceilI_eq (m D : Int) (hD : 0 < D) :
    ceilI m D = m / D + (if m % D = 0 then 0 else 1) := by
  obtain ⟨hm, hr0, hrD, h1, h2, h3⟩ := trunc_facts m D hD
  generalize m / D = q at *
  generalize m % D = r at *
  unfold ceilI
  dsimp only
  have e1 : (q + 1) * D = q * D + D := by rw [Int.add_mul, Int.one_mul]
  by_cases hm0 : 0 ≤ m
  · rw [h1 hm0]
    by_cases hr : r = 0
    · simp only [hr, ite_true]; split <;> omega
    · simp only [hr, ↓reduceIte]; split <;> omega
  · have hm0 : m < 0 := by omega
    by_cases hr : r = 0
    · rw [h2 hm0 hr]; simp only [hr, ite_true]; split <;> omega
    · rw [h3 hm0 (by omega), e1]; simp only [hr, ↓reduceIte]; split <;> omega

/-- Ceiling characterisation: `(r - 1) * D < m <= r * D`. -/
theorem ceilI_spec (m D : Int) (hD : 0 < D) :
    (ceilI m D - 1) * D < m ∧ m ≤ ceilI m D * D := by
  rw [ceilI_eq m D hD]
  have hm := Int.emod_def m D
  have hc := Int.mul_comm D (m / D)
  have h0 := Int.emod_nonneg m (show D ≠ 0 by omega)
  have h1 := Int.emod_lt_of_pos m hD
  generalize m / D = q at *
  generalize m % D = r at *
  have e1 : (q + 1) * D = q * D + D := by rw [Int.add_mul, Int.one_mul]
  have e2 : (q + 1 - 1) * D = q * D := by rw [Int.add_sub_cancel]
  have e3 : (q + 0 - 1) * D = q * D - D := by
    rw [Int.add_zero, Int.sub_mul, Int.one_mul]
  by_cases hr : r = 0
  · simp only [hr, ↓reduceIte]; rw [e3, Int.add_zero]; omega
  · simp only [hr, ↓reduceIte]; rw [e2, e1]; omega

end VfeProofs.ResolveRow

#print axioms VfeProofs.ResolveRow.resolveB_eq_resolveA
#print axioms VfeProofs.ResolveRow.resolveB_length
#print axioms VfeProofs.ResolveRow.floorI_spec
#print axioms VfeProofs.ResolveRow.floorI_eq
#print axioms VfeProofs.ResolveRow.ceilI_spec
#print axioms VfeProofs.ResolveRow.ceilI_eq
#print axioms VfeProofs.ResolveRow.ceilI_spec
