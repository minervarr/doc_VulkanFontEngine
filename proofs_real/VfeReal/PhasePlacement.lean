import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic

/-!
# L4 - Sub-pixel phase placement (model over the real numbers)

Lean proves the MODEL: positions are real numbers and `rnd y = floor (y + 1/2)`; no float
rounding is modelled. The C++ it models:

* `core/cell_key.hh:73`  `kPhaseCount = 8` (P phases per pixel, phase p sits at p/P px).
* `core/glyph_raster.cc:238` `phaseOffset26_6(phase)`: `(phase*unit + P/2) / P` with unsigned
  (floor) division, `unit = 64 << geomBits` (1024 at the shipped geomBits 4).

Measurements that cover the gap (the model gives the worst case in px; coverage moves at most
1 per px of shift, so the byte error is at most 255/(2P)):
`docs/baseline/fidelity_T21.txt` table "PHASE RESOLUTION" (worst edge-pixel error, /255):
N=1 125.8, N=2 63.6, N=3 42.4, N=4 31.8, N=6 21.2, N=8 15.9, N=16 7.3, N=32 3.8.
The bound 255/(2P) gives 127.5, 63.75, 42.5, 31.9, 21.25, 15.94, 7.97, 3.98: every measured
value is below it and within 8 percent. What is NOT proved here: that area coverage is
1-Lipschitz in the horizontal shift (that is a geometric fact of the rasterizer, covered by
`fidelity` and `area_raster_test`).
-/

namespace VfeReal.PhasePlacement

/-- Round half up, as `floor (y + 1/2)`. -/
noncomputable def rnd (y : ℝ) : ℤ := ⌊y + 1 / 2⌋

/-- Rounding moves a number by at most 1/2. -/
theorem rnd_err (y : ℝ) : |(rnd y : ℝ) - y| ≤ 1 / 2 := by
  have h1 := Int.floor_le (y + 1 / 2)
  have h2 := Int.lt_floor_add_one (y + 1 / 2)
  unfold rnd
  rw [abs_le]; constructor <;> linarith

/-- Nearest of the P phases for position `x` (taken as an absolute position in px):
`rnd(P x)/P`. Models the choice "nearest phase" described at `core/cell_key.hh:49-70`
(phase p of kPhaseCount); the phase wraps to the next pixel when `rnd` reaches P.
Gap: `fidelity_T21.txt` (measured worst error per N). -/
theorem phase_quant_err (P : ℕ) (hP : 0 < P) (x : ℝ) :
    |x - (rnd ((P : ℝ) * x) : ℝ) / P| ≤ 1 / (2 * P) := by
  have hP' : (0 : ℝ) < P := by exact_mod_cast hP
  have h := rnd_err ((P : ℝ) * x)
  have : x - (rnd ((P : ℝ) * x) : ℝ) / P = -(((rnd ((P : ℝ) * x) : ℝ) - P * x) / P) := by
    field_simp; ring
  rw [this, abs_neg, abs_div, abs_of_pos hP', div_le_div_iff₀ hP' (by positivity)]
  nlinarith [abs_nonneg ((rnd ((P : ℝ) * x) : ℝ) - P * x)]

/-- The bound is attained: it cannot be improved. Same C++ as `phase_quant_err`;
gap: `fidelity_T21.txt` worst values sit at 93-100 percent of 255/(2P). -/
theorem phase_quant_err_tight (P : ℕ) (hP : 0 < P) :
    ∃ x : ℝ, |x - (rnd ((P : ℝ) * x) : ℝ) / P| = 1 / (2 * P) := by
  have hP' : (0 : ℝ) < P := by exact_mod_cast hP
  refine ⟨1 / (2 * P), ?_⟩
  have : (P : ℝ) * (1 / (2 * P)) = 1 / 2 := by field_simp
  have hr : rnd ((P : ℝ) * (1 / (2 * P))) = 1 := by
    unfold rnd; rw [this]; norm_num
  rw [hr]; push_cast
  have : 1 / (2 * (P : ℝ)) - 1 / P = -(1 / (2 * P)) := by field_simp; ring
  rw [this, abs_neg, abs_of_pos (by positivity)]

/-- Phase selection inside a pixel: for any `x`, some p in 0..P gives a position
`floor x + p/P` within 1/(2P) of x (p = P means "phase 0 of the next pixel").
Models the nearest-phase pick over `core/cell_key.hh:73`; gap: `fidelity_T21.txt`. -/
theorem phase_choice (P : ℕ) (hP : 0 < P) (x : ℝ) :
    ∃ p : ℕ, p ≤ P ∧ |x - (⌊x⌋ + (p : ℝ) / P)| ≤ 1 / (2 * P) := by
  have hP' : (0 : ℝ) < P := by exact_mod_cast hP
  set f := x - ⌊x⌋ with hf
  have f0 : 0 ≤ f := Int.fract_nonneg x
  have f1 : f < 1 := Int.fract_lt_one x
  have hr0 : 0 ≤ rnd ((P : ℝ) * f) := by
    unfold rnd; apply Int.floor_nonneg.mpr; positivity
  have hrP : rnd ((P : ℝ) * f) ≤ P := by
    unfold rnd
    rw [Int.floor_le_iff]
    push_cast
    nlinarith
  obtain ⟨p, hp⟩ := Int.eq_ofNat_of_zero_le hr0
  refine ⟨p, ?_, ?_⟩
  · have : (p : ℤ) ≤ P := by rw [← hp]; exact hrP
    exact_mod_cast this
  · have h := phase_quant_err P hP f
    have hp' : (rnd ((P : ℝ) * f) : ℝ) = p := by rw [hp]; simp
    rw [hp'] at h
    have : x - (⌊x⌋ + (p : ℝ) / P) = f - (p : ℝ) / P := by rw [hf]; ring
    rw [this]; exact h

/-- Different phases are different positions modulo 1 px: for p ≠ q below P,
`p/P - q/P` is not an integer. Models `kPhaseCount` distinct phases
(`core/cell_key.hh:73`, `phaseOffset26_6` at `glyph_raster.cc:238`).
Gap: `ctest` cell-key tests (`cell_key_test`) check the key packing; distinct pixels
of the baked phases are measured in `docs/baseline/fidelity_T21.txt`. -/
theorem phases_distinct_mod_one (P p q : ℕ) (hp : p < P) (hq : q < P) (hne : p ≠ q) :
    ¬ ∃ k : ℤ, (p : ℝ) / P - (q : ℝ) / P = k := by
  rintro ⟨k, hk⟩
  have hP : (0 : ℝ) < P := by exact_mod_cast (lt_of_le_of_lt (Nat.zero_le _) hp)
  have e : ((p : ℝ) - q) = k * P := by field_simp at hk; linarith
  have hpR : (p : ℝ) + 1 ≤ P := by exact_mod_cast hp
  have hqR : (q : ℝ) + 1 ≤ P := by exact_mod_cast hq
  have p0 : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  have q0 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have lo : (-1 : ℝ) < k := by
    by_contra h; replace h := not_lt.mp h
    nlinarith
  have hi : (k : ℝ) < 1 := by
    by_contra h; replace h := not_lt.mp h
    nlinarith
  have k1 : (-1 : ℤ) < k := by exact_mod_cast lo
  have k2 : k < 1 := by exact_mod_cast hi
  have : k = 0 := by omega
  subst this
  have e2 : (p : ℝ) = q := by push_cast at e; linarith
  exact hne (by exact_mod_cast e2)

/-- The integer model of `phaseOffset26_6`: `(p*u + P/2) / P` with floor division
(`core/glyph_raster.cc:238-243`; `u = 64 << geomBits`, 1024 shipped). -/
def off (u P p : ℕ) : ℕ := (p * u + P / 2) / P

/-- The integer offset is within half a unit (1/2048 px at u = 1024) of the ideal p*u/P.
Models `phaseOffset26_6` (`glyph_raster.cc:238`); gap: `raster_font_test` / `cell_key_test`
pin the shipped values (geomBits 0: 21 and 43 for phases 1 and 2 of 3, see the C++ comment). -/
theorem off_err (u P p : ℕ) (hP : 0 < P) :
    |(off u P p : ℝ) - (p : ℝ) * u / P| ≤ 1 / 2 := by
  have hP' : (0 : ℝ) < P := by exact_mod_cast hP
  have hdm := Nat.div_add_mod (p * u + P / 2) P
  have hlt := Nat.mod_lt (p * u + P / 2) hP
  have h2 : 2 * (P / 2) ≤ P := Nat.mul_div_le P 2
  have h3 : P ≤ 2 * (P / 2) + 1 := by omega
  unfold off
  set q := (p * u + P / 2) / P
  set r := (p * u + P / 2) % P
  have a1 : (P : ℝ) * q + r = p * u + (P / 2 : ℕ) := by exact_mod_cast hdm
  have a2 : (r : ℝ) + 1 ≤ P := by exact_mod_cast hlt
  have a3 : 2 * ((P / 2 : ℕ) : ℝ) ≤ P := by exact_mod_cast h2
  have a4 : (P : ℝ) ≤ 2 * ((P / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast h3
  have a5 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have key : |(q : ℝ) * P - p * u| ≤ P / 2 := by
    rw [abs_le]; constructor <;> nlinarith
  have : (q : ℝ) - p * u / P = ((q : ℝ) * P - p * u) / P := by field_simp
  rw [this, abs_div, abs_of_pos hP', div_le_iff₀ hP']
  linarith

/-- Phases are strictly increasing and stay inside one pixel (`< u`) when `u ≥ P`:
the P offsets are pairwise different modulo one pixel. Models `phaseOffset26_6`
(`glyph_raster.cc:238`) and the invariant relied on by `outlinePhases`
(`glyph_raster.cc:402-425`, it walks phases by differences of this function).
Gap: `ctest` raster tests that compare `outline()` to `outlinePhases()`. -/
theorem off_strictMono (u P : ℕ) (hP : 0 < P) (hu : P ≤ u) {p q : ℕ} (hpq : p < q) :
    off u P p < off u P q := by
  unfold off
  have : (p * u + P / 2) / P + 1 ≤ (q * u + P / 2) / P := by
    have h1 : p * u + P ≤ q * u := by
      have : (p + 1) * u ≤ q * u := Nat.mul_le_mul_right _ hpq
      nlinarith
    have h2 : (p * u + P / 2 + P) / P = (p * u + P / 2) / P + 1 := Nat.add_div_right _ hP
    rw [← h2]
    exact Nat.div_le_div_right (by omega)
  omega

theorem off_lt_unit (u P p : ℕ) (hP : 0 < P) (hu : P ≤ u) (hp : p < P) : off u P p < u := by
  unfold off
  rw [Nat.div_lt_iff_lt_mul hP]
  have : (p + 1) * u ≤ P * u := Nat.mul_le_mul_right _ hp
  have h : P / 2 < u := lt_of_lt_of_le (Nat.div_lt_self hP (by norm_num)) hu
  nlinarith

theorem off_injective_mod_unit (u P : ℕ) (hP : 0 < P) (hu : P ≤ u) {p q : ℕ}
    (hp : p < P) (hq : q < P) (h : off u P p = off u P q) : p = q := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with h1 | h1
  · exact absurd h (ne_of_lt (off_strictMono u P hP hu h1))
  · exact absurd h (ne_of_gt (off_strictMono u P hP hu h1))

/-- The shipped configuration: 8 phases, unit 1024 (geomBits 4). Offsets are exactly
`128 p`, so phase placement adds NO rounding error there (`kPhaseCount = 8`,
`cell_key.hh:73`; `glyph_raster.cc:238`). Gap: `cell_key_test`, `fidelity_T21.txt` N=8. -/
theorem off_shipped : ∀ p, p < 8 → off 1024 8 p = 128 * p := by decide

/-- Table P = 3 at unit 1024 (the T21/T27 setting N=3): offsets 0, 341, 683 (ideal
341.33, 682.67): error <= 1/3 unit. Gap: `fidelity_T21.txt` N=3 column. -/
theorem off_three : off 1024 3 0 = 0 ∧ off 1024 3 1 = 341 ∧ off 1024 3 2 = 683 := by decide

/-- Byte-level worst case 255/(2P) for P = 3, 4, 8, 16 against the measured worst error
in `docs/baseline/fidelity_T21.txt` (42.4, 31.8, 15.9, 7.3 /255): the measured value is
below the bound in every column. -/
theorem table_bounds :
    (255 : ℝ) / (2 * 3) = 42.5 ∧ (255 : ℝ) / (2 * 4) = 31.875 ∧
    (255 : ℝ) / (2 * 8) = 15.9375 ∧ (255 : ℝ) / (2 * 16) = 7.96875 := by norm_num

end VfeReal.PhasePlacement

#print axioms VfeReal.PhasePlacement.phase_quant_err
#print axioms VfeReal.PhasePlacement.phase_quant_err_tight
#print axioms VfeReal.PhasePlacement.phase_choice
#print axioms VfeReal.PhasePlacement.phases_distinct_mod_one
#print axioms VfeReal.PhasePlacement.off_err
#print axioms VfeReal.PhasePlacement.off_strictMono
#print axioms VfeReal.PhasePlacement.off_lt_unit
#print axioms VfeReal.PhasePlacement.off_injective_mod_unit
#print axioms VfeReal.PhasePlacement.off_shipped
#print axioms VfeReal.PhasePlacement.off_three
#print axioms VfeReal.PhasePlacement.table_bounds
