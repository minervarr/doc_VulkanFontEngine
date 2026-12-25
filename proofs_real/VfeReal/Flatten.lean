import Mathlib.Data.Real.Basic
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-!
# L5 - Flattening of Bezier curves by uniform subdivision (model over the reals)

Lean proves the MODEL: points live in any real normed space `V` (the plane in the engine),
arithmetic is exact (no float rounding in `t = i/n`, in the Bernstein evaluation or in the
`sqrt`). The C++ it models:

* `core/glyph_raster.cc:147` `stepsForDeviation(d)`: `n = ceil(sqrt(d / flatTol))`, clamped to
  `[1, 1024]`; `core/exact_cov.hh:38` `stepsFor(d)`, same with `kTol = 1/VFE_EXACT_TOL_DENOM`
  (2048) and `kMaxSteps` 1024; `flatTol = 1/2048` at `core/raster_tuning.hh:13`.
* Quadratic: `glyph_raster.cc:204` and `exact_cov.hh:65`: `d = |P0 - 2 P1 + P2| * 0.125`.
* Cubic: `glyph_raster.cc:222-225` and `exact_cov.hh:66-67`: `d = 0.75 * max(|P0-2P1+P2|, |P1-2P2+P3|)`.
* The polyline vertices are `B(i/n)`, `i = 1..n` (`glyph_raster.cc:205-210`, `exact_cov.hh:79-86`).

Measurements that cover the gap: `docs/baseline/exact_T22.txt` and `fidelity_T20_after.txt`
(coverage against the exact reference at 1/2048), `area_raster_test` (flattening vs analytic
curve) and the float rounding of `(float)i/(float)n` which this model does not include.

FINDING (quadratic): the C++ comment "|P0 - 2*P1 + P2| / 8 is the quadratic's maximum
deviation from its chord" (`glyph_raster.cc:203`) is false: the maximum deviation of the whole
curve from its chord is `|P0 - 2 P1 + P2| / 4` (`quad_whole_dev_tight`). With `d = |D|/8`
the guarantee proved here is `2 * tol` (that is 1/1024 px, not 1/2048 px), and it is tight
(`quad_dev_tight`). The cubic constant 3/4 is right and gives exactly `tol`.
-/

namespace VfeReal.Flatten

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Quadratic Bezier, Bernstein form. -/
def quadB (P0 P1 P2 : V) (t : ℝ) : V :=
  ((1 - t) ^ 2) • P0 + (2 * t * (1 - t)) • P1 + (t ^ 2) • P2

/-- Cubic Bezier, Bernstein form. -/
def cubB (P0 P1 P2 P3 : V) (t : ℝ) : V :=
  ((1 - t) ^ 3) • P0 + (3 * t * (1 - t) ^ 2) • P1 + (3 * t ^ 2 * (1 - t)) • P2 + (t ^ 3) • P3

/-- Point of the chord between `B a` and `B (a+h)` at fraction `s`. -/
def chordPt (B : ℝ → V) (a h s : ℝ) : V := (1 - s) • B a + s • B (a + h)

/-- Exact error of one uniform piece of a quadratic: `B(a+s h) - chord = -(s(1-s)h^2) D`,
`D = P0 - 2 P1 + P2`. Models the polyline vertex placement `glyph_raster.cc:205-210`. -/
theorem quad_piece_identity (P0 P1 P2 : V) (a h s : ℝ) :
    quadB P0 P1 P2 (a + s * h) - chordPt (quadB P0 P1 P2) a h s
      = (-(s * (1 - s) * h ^ 2)) • (P0 - (2 : ℝ) • P1 + P2) := by
  unfold quadB chordPt
  module

/-- Whole-curve deviation from the chord is exactly `s(1-s)|D|`, maximal `|D|/4` at s = 1/2
(n = 1). This is what `glyph_raster.cc:203` calls `|D|/8`: it is `|D|/4`.
Gap: `area_raster_test`. -/
theorem quad_whole_dev_tight (P0 P1 P2 : V) :
    ‖quadB P0 P1 P2 (0 + (1 / 2) * 1) - chordPt (quadB P0 P1 P2) 0 1 (1 / 2)‖
      = ‖P0 - (2 : ℝ) • P1 + P2‖ / 4 := by
  rw [quad_piece_identity, norm_smul, Real.norm_eq_abs]
  have : |(-((1 / 2 : ℝ) * (1 - 1 / 2) * 1 ^ 2))| = 1 / 4 := by norm_num [abs_of_neg]
  rw [this]; ring

/-- Piece error of a quadratic cut into pieces of parameter width `h`, `0 <= s <= 1`:
`|B(a+s h) - chord| <= h^2 |D| / 4`. Models `glyph_raster.cc:204-210`. -/
theorem quad_piece_bound (P0 P1 P2 : V) (a h s : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    ‖quadB P0 P1 P2 (a + s * h) - chordPt (quadB P0 P1 P2) a h s‖
      ≤ h ^ 2 * ‖P0 - (2 : ℝ) • P1 + P2‖ / 4 := by
  rw [quad_piece_identity, norm_smul, Real.norm_eq_abs]
  have h1 : |(-(s * (1 - s) * h ^ 2))| = s * (1 - s) * h ^ 2 := by
    rw [abs_neg, abs_of_nonneg]; have := sq_nonneg h; have : 0 ≤ 1 - s := by linarith
    positivity
  rw [h1]
  have hm : s * (1 - s) ≤ 1 / 4 := by nlinarith [sq_nonneg (s - 1 / 2)]
  have hn := norm_nonneg (P0 - (2 : ℝ) • P1 + P2)
  have hh := sq_nonneg h
  nlinarith [mul_nonneg hh hn]

/-- The piece bound is attained (s = 1/2, any piece): the factor is not slack. -/
theorem quad_dev_tight (P0 P1 P2 : V) (a h : ℝ) :
    ‖quadB P0 P1 P2 (a + (1 / 2) * h) - chordPt (quadB P0 P1 P2) a h (1 / 2)‖
      = h ^ 2 * ‖P0 - (2 : ℝ) • P1 + P2‖ / 4 := by
  rw [quad_piece_identity, norm_smul, Real.norm_eq_abs]
  have : |(-((1 / 2 : ℝ) * (1 - 1 / 2) * h ^ 2))| = h ^ 2 / 4 := by
    rw [abs_neg, abs_of_nonneg (by positivity)]; ring
  rw [this]; ring

/-- Every parameter `t` in `[0,1]` lies in piece `i < n` at fraction `s in [0,1]`. -/
theorem piece_of_param (n : ℕ) (hn : 0 < n) (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    ∃ (i : ℕ) (s : ℝ), i < n ∧ 0 ≤ s ∧ s ≤ 1 ∧ t = (i : ℝ) / n + s * (1 / n) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  set i := min ⌊(n : ℝ) * t⌋₊ (n - 1) with hi
  have hi_lt : i < n := lt_of_le_of_lt (min_le_right _ _) (Nat.sub_lt hn one_pos)
  refine ⟨i, (n : ℝ) * t - i, hi_lt, ?_, ?_, ?_⟩
  · have : (i : ℝ) ≤ ⌊(n : ℝ) * t⌋₊ := by exact_mod_cast min_le_left _ _
    have := Nat.floor_le (show 0 ≤ (n : ℝ) * t by positivity)
    linarith
  · by_cases hc : ⌊(n : ℝ) * t⌋₊ ≤ n - 1
    · have hie : i = ⌊(n : ℝ) * t⌋₊ := min_eq_left hc
      have hlt := Nat.lt_floor_add_one ((n : ℝ) * t)
      rw [hie]; linarith
    · have : i = n - 1 := min_eq_right (by omega)
      have e : (i : ℝ) = n - 1 := by rw [this]; push_cast [Nat.cast_sub (show 1 ≤ n from hn)]; ring
      have : (n : ℝ) * t ≤ n := by nlinarith
      rw [e]; linarith
  · field_simp; ring

/-- MAIN (quadratic, any n >= 1). For every point of the curve there is a point of the
polyline `B(0/n),...,B(n/n)` (on piece i) within `|D|/(4 n^2)`; and every point of every
polyline segment is within the same distance of the curve point of the same parameter.
So the Hausdorff distance between curve and polyline is `<= |D|/(4 n^2)`.
Models `glyph_raster.cc:204-210` / `exact_cov.hh:65,79-86` (vertices B(i/n)).
Gap: `area_raster_test`, `exact_T22.txt`; float rounding of `i/n` and clamp n<=1024 NOT here. -/
theorem quad_polyline_hausdorff (P0 P1 P2 : V) (n : ℕ) (hn : 0 < n) :
    (∀ t : ℝ, 0 ≤ t → t ≤ 1 → ∃ (i : ℕ) (s : ℝ), i < n ∧ 0 ≤ s ∧ s ≤ 1 ∧
        ‖quadB P0 P1 P2 t - chordPt (quadB P0 P1 P2) ((i : ℝ) / n) (1 / n) s‖
          ≤ ‖P0 - (2 : ℝ) • P1 + P2‖ / (4 * (n : ℝ) ^ 2)) ∧
    (∀ (i : ℕ) (s : ℝ), 0 ≤ s → s ≤ 1 →
        ‖quadB P0 P1 P2 ((i : ℝ) / n + s * (1 / n)) - chordPt (quadB P0 P1 P2) ((i : ℝ) / n) (1 / n) s‖
          ≤ ‖P0 - (2 : ℝ) • P1 + P2‖ / (4 * (n : ℝ) ^ 2)) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have key : ∀ (i : ℕ) (s : ℝ), 0 ≤ s → s ≤ 1 →
      ‖quadB P0 P1 P2 ((i : ℝ) / n + s * (1 / n)) - chordPt (quadB P0 P1 P2) ((i : ℝ) / n) (1 / n) s‖
        ≤ ‖P0 - (2 : ℝ) • P1 + P2‖ / (4 * (n : ℝ) ^ 2) := by
    intro i s h0 h1
    have := quad_piece_bound P0 P1 P2 ((i : ℝ) / n) (1 / n) s h0 h1
    calc _ ≤ _ := this
      _ = _ := by field_simp
  refine ⟨?_, key⟩
  intro t h0 h1
  obtain ⟨i, s, hi, hs0, hs1, ht⟩ := piece_of_param n hn t h0 h1
  exact ⟨i, s, hi, hs0, hs1, by rw [ht]; exact key i s hs0 hs1⟩

/-- The step rule of the C++ with its real-number reading: `n = ceil(sqrt(d/tol))`
(`glyph_raster.cc:150`, `exact_cov.hh:40`, before the clamps). `n^2 * tol >= d`. -/
theorem steps_sq_ge (d tol : ℝ) (htol : 0 < tol) (hd : 0 ≤ d) :
    d ≤ tol * ((⌈Real.sqrt (d / tol)⌉₊ : ℝ)) ^ 2 := by
  have h1 : Real.sqrt (d / tol) ≤ ⌈Real.sqrt (d / tol)⌉₊ := Nat.le_ceil _
  have h2 : d / tol ≤ ((⌈Real.sqrt (d / tol)⌉₊ : ℝ)) ^ 2 := by
    calc d / tol = (Real.sqrt (d / tol)) ^ 2 := (Real.sq_sqrt (by positivity)).symm
      _ ≤ _ := by gcongr
  rw [div_le_iff₀ htol] at h2
  linarith

/-- The C++ count with its clamp `n >= 1` (`glyph_raster.cc:151`, `exact_cov.hh:41`) satisfies
`d <= tol n^2` whenever the upper clamp (1024) is not active. Models `stepsForDeviation`. -/
theorem steps_ok (d tol : ℝ) (htol : 0 < tol) (hd : 0 ≤ d) :
    0 < max 1 ⌈Real.sqrt (d / tol)⌉₊ ∧ d ≤ tol * ((max 1 ⌈Real.sqrt (d / tol)⌉₊ : ℕ) : ℝ) ^ 2 := by
  refine ⟨lt_of_lt_of_le one_pos (le_max_left _ _), ?_⟩
  refine (steps_sq_ge d tol htol hd).trans ?_
  have : ((⌈Real.sqrt (d / tol)⌉₊ : ℕ) : ℝ) ≤ ((max 1 ⌈Real.sqrt (d / tol)⌉₊ : ℕ) : ℝ) := by
    exact_mod_cast le_max_right _ _
  have h0 : (0 : ℝ) ≤ ((⌈Real.sqrt (d / tol)⌉₊ : ℕ) : ℝ) := Nat.cast_nonneg _
  have := pow_le_pow_left₀ h0 this 2
  nlinarith

/-- C++ rule for a QUADRATIC, `d = |D|/8`, `n >= 1` with `n^2 tol >= d` (as produced by
`stepsForDeviation` when the 1024 clamp is not active, i.e. `d <= tol * 1024^2`):
the polyline deviates by at most `2 * tol`. This is the CORRECTED statement; the plan's
(and the C++ comment's) `tol` is false by a factor 2 (`quad_dev_tight`, FINDING).
Models `glyph_raster.cc:204-210`. Gap: `area_raster_test`, `exact_T22.txt`. -/
theorem quad_cpp_guarantee (P0 P1 P2 : V) (n : ℕ) (hn : 0 < n) (tol : ℝ) (htol : 0 < tol)
    (hd : ‖P0 - (2 : ℝ) • P1 + P2‖ * (1 / 8) ≤ tol * (n : ℝ) ^ 2) :
    ∀ (i : ℕ) (s : ℝ), 0 ≤ s → s ≤ 1 →
      ‖quadB P0 P1 P2 ((i : ℝ) / n + s * (1 / n)) - chordPt (quadB P0 P1 P2) ((i : ℝ) / n) (1 / n) s‖
        ≤ 2 * tol := by
  intro i s h0 h1
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  refine ((quad_polyline_hausdorff P0 P1 P2 n hn).2 i s h0 h1).trans ?_
  rw [div_le_iff₀ (by positivity)]
  nlinarith

/-- Fully assembled quadratic statement with the actual C++ step count
`n = max 1 (ceil (sqrt (d / tol)))`, `d = |D|/8`: deviation `<= 2 tol` provided `n <= 1024`
is not clamped (`d <= tol * 1024^2`; at tol = 1/2048 that is `d <= 512 px`).
Models `glyph_raster.cc:147-153,204-210`. -/
theorem quad_cpp_stepsFor (P0 P1 P2 : V) (tol : ℝ) (htol : 0 < tol) :
    ∀ (i : ℕ) (s : ℝ), 0 ≤ s → s ≤ 1 →
      ‖quadB P0 P1 P2 ((i : ℝ) / (max 1 ⌈Real.sqrt (‖P0 - (2 : ℝ) • P1 + P2‖ * (1 / 8) / tol)⌉₊ : ℕ)
          + s * (1 / (max 1 ⌈Real.sqrt (‖P0 - (2 : ℝ) • P1 + P2‖ * (1 / 8) / tol)⌉₊ : ℕ)))
        - chordPt (quadB P0 P1 P2)
            ((i : ℝ) / (max 1 ⌈Real.sqrt (‖P0 - (2 : ℝ) • P1 + P2‖ * (1 / 8) / tol)⌉₊ : ℕ))
            (1 / (max 1 ⌈Real.sqrt (‖P0 - (2 : ℝ) • P1 + P2‖ * (1 / 8) / tol)⌉₊ : ℕ)) s‖
        ≤ 2 * tol := by
  have h := steps_ok (‖P0 - (2 : ℝ) • P1 + P2‖ * (1 / 8)) tol htol (by positivity)
  exact quad_cpp_guarantee P0 P1 P2 _ h.1 tol htol h.2

/-- If the quadratic's count used `|D|/4` (the true maximum) instead of `|D|/8`, the
guarantee would be exactly `tol`. Corrected rule for `glyph_raster.cc:204`. -/
theorem quad_corrected_guarantee (P0 P1 P2 : V) (n : ℕ) (hn : 0 < n) (tol : ℝ) (htol : 0 < tol)
    (hd : ‖P0 - (2 : ℝ) • P1 + P2‖ * (1 / 4) ≤ tol * (n : ℝ) ^ 2) :
    ∀ (i : ℕ) (s : ℝ), 0 ≤ s → s ≤ 1 →
      ‖quadB P0 P1 P2 ((i : ℝ) / n + s * (1 / n)) - chordPt (quadB P0 P1 P2) ((i : ℝ) / n) (1 / n) s‖
        ≤ tol := by
  intro i s h0 h1
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  refine ((quad_polyline_hausdorff P0 P1 P2 n hn).2 i s h0 h1).trans ?_
  rw [div_le_iff₀ (by positivity)]
  nlinarith

/-- Exact error identity of one uniform piece of a cubic, `D1 = P0-2P1+P2`, `D2 = P1-2P2+P3`,
piece `[a, a+h]`. Models `glyph_raster.cc:222-230`, `exact_cov.hh:88-97`. -/
theorem cubic_piece_identity (P0 P1 P2 P3 : V) (a h s : ℝ) :
    cubB P0 P1 P2 P3 (a + s * h) - chordPt (cubB P0 P1 P2 P3) a h s
      = (-(s * (1 - s) * h ^ 2)) •
        ((2 - s) • ((1 - a) • (P0 - (2 : ℝ) • P1 + P2) + a • (P1 - (2 : ℝ) • P2 + P3))
         + (1 + s) • ((1 - a - h) • (P0 - (2 : ℝ) • P1 + P2) + (a + h) • (P1 - (2 : ℝ) • P2 + P3))) := by
  unfold cubB chordPt
  module

/-- Cubic piece bound: with `M = max(|D1|,|D2|)`, a piece of width `h` inside `[0,1]` deviates
by at most `(3/4) h^2 M`. Models `glyph_raster.cc:222-230`. Gap: `area_raster_test`. -/
theorem cubic_piece_bound (P0 P1 P2 P3 : V) (a h s : ℝ) (ha : 0 ≤ a) (hah : a + h ≤ 1)
    (hh : 0 ≤ h) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    ‖cubB P0 P1 P2 P3 (a + s * h) - chordPt (cubB P0 P1 P2 P3) a h s‖
      ≤ (3 / 4) * h ^ 2 * max ‖P0 - (2 : ℝ) • P1 + P2‖ ‖P1 - (2 : ℝ) • P2 + P3‖ := by
  rw [cubic_piece_identity, norm_smul, Real.norm_eq_abs]
  set D1 := P0 - (2 : ℝ) • P1 + P2
  set D2 := P1 - (2 : ℝ) • P2 + P3
  set M := max ‖D1‖ ‖D2‖ with hM
  have m1 : ‖D1‖ ≤ M := le_max_left _ _
  have m2 : ‖D2‖ ≤ M := le_max_right _ _
  have conv : ∀ u v : ℝ, 0 ≤ u → 0 ≤ v → u + v = 1 → ‖u • D1 + v • D2‖ ≤ M := by
    intro u v hu hv huv
    calc ‖u • D1 + v • D2‖ ≤ ‖u • D1‖ + ‖v • D2‖ := norm_add_le _ _
      _ = u * ‖D1‖ + v * ‖D2‖ := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hu, abs_of_nonneg hv]
      _ ≤ u * M + v * M := by gcongr
      _ = M := by rw [← add_mul, huv, one_mul]
  have c1 := conv (1 - a) a (by linarith) ha (by ring)
  have c2 := conv (1 - a - h) (a + h) (by linarith) (by linarith) (by ring)
  have hM0 : 0 ≤ M := le_trans (norm_nonneg _) m1
  have t1 : ‖(2 - s) • ((1 - a) • D1 + a • D2) + (1 + s) • ((1 - a - h) • D1 + (a + h) • D2)‖ ≤ 3 * M := by
    calc _ ≤ ‖(2 - s) • ((1 - a) • D1 + a • D2)‖ + ‖(1 + s) • ((1 - a - h) • D1 + (a + h) • D2)‖ :=
          norm_add_le _ _
      _ = (2 - s) * ‖(1 - a) • D1 + a • D2‖ + (1 + s) * ‖(1 - a - h) • D1 + (a + h) • D2‖ := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_of_nonneg (by linarith : (0 : ℝ) ≤ 2 - s), abs_of_nonneg (by linarith : (0 : ℝ) ≤ 1 + s)]
      _ ≤ (2 - s) * M + (1 + s) * M := by
          gcongr <;> first | linarith | exact c1 | exact c2
      _ = 3 * M := by ring
  have hc : |(-(s * (1 - s) * h ^ 2))| = s * (1 - s) * h ^ 2 := by
    rw [abs_neg, abs_of_nonneg]
    have : 0 ≤ 1 - s := by linarith
    positivity
  rw [hc]
  have hm : s * (1 - s) ≤ 1 / 4 := by nlinarith [sq_nonneg (s - 1 / 2)]
  have hh2 := sq_nonneg h
  calc s * (1 - s) * h ^ 2 * _ ≤ s * (1 - s) * h ^ 2 * (3 * M) := by
        gcongr
    _ ≤ (1 / 4) * h ^ 2 * (3 * M) := by gcongr
    _ = _ := by ring

/-- MAIN (cubic): uniform pieces of width `1/n`, every polyline point is within
`(3/4) M / n^2` of the curve point of the same parameter; every curve point is within the
same distance of the polyline. With the C++ `d = 0.75 M` and `n^2 tol >= d`, the deviation
is `<= tol` (exact: the cubic constant of the C++ is right). Models
`glyph_raster.cc:222-230`, `exact_cov.hh:66-67,88-97`. Gap: `area_raster_test`,
`exact_T22.txt`; clamp at 1024 and float rounding NOT modelled. -/
theorem cubic_cpp_guarantee (P0 P1 P2 P3 : V) (n : ℕ) (hn : 0 < n) (tol : ℝ)
    (htol : 0 < tol)
    (hd : (3 / 4) * max ‖P0 - (2 : ℝ) • P1 + P2‖ ‖P1 - (2 : ℝ) • P2 + P3‖ ≤ tol * (n : ℝ) ^ 2) :
    (∀ (i : ℕ) (s : ℝ), i < n → 0 ≤ s → s ≤ 1 →
      ‖cubB P0 P1 P2 P3 ((i : ℝ) / n + s * (1 / n))
        - chordPt (cubB P0 P1 P2 P3) ((i : ℝ) / n) (1 / n) s‖ ≤ tol) ∧
    (∀ t : ℝ, 0 ≤ t → t ≤ 1 → ∃ (i : ℕ) (s : ℝ), i < n ∧ 0 ≤ s ∧ s ≤ 1 ∧
      ‖cubB P0 P1 P2 P3 t - chordPt (cubB P0 P1 P2 P3) ((i : ℝ) / n) (1 / n) s‖ ≤ tol) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have key : ∀ (i : ℕ) (s : ℝ), i < n → 0 ≤ s → s ≤ 1 →
      ‖cubB P0 P1 P2 P3 ((i : ℝ) / n + s * (1 / n))
        - chordPt (cubB P0 P1 P2 P3) ((i : ℝ) / n) (1 / n) s‖ ≤ tol := by
    intro i s hi h0 h1
    have hi' : (i : ℝ) + 1 ≤ n := by exact_mod_cast hi
    have := cubic_piece_bound P0 P1 P2 P3 ((i : ℝ) / n) (1 / n) s (by positivity)
      (by rw [← add_div, div_le_one hn']; exact hi') (by positivity) h0 h1
    refine this.trans ?_
    set M := max ‖P0 - (2 : ℝ) • P1 + P2‖ ‖P1 - (2 : ℝ) • P2 + P3‖
    have : (3 / 4) * (1 / (n : ℝ)) ^ 2 * M = ((3 / 4) * M) / (n : ℝ) ^ 2 := by field_simp
    rw [this, div_le_iff₀ (by positivity)]
    linarith
  refine ⟨key, ?_⟩
  intro t h0 h1
  obtain ⟨i, s, hi, hs0, hs1, ht⟩ := piece_of_param n hn t h0 h1
  exact ⟨i, s, hi, hs0, hs1, by rw [ht]; exact key i s hi hs0 hs1⟩

/-- Cost side of the A/B 1/2048 vs 1/512 (decision input, T20/T22). Tolerance 4x larger
halves the (real) step count: `sqrt(d/(4 tol)) = sqrt(d/tol)/2`. Models `stepsForDeviation`
(`glyph_raster.cc:147-153`). The price is a 4x larger guaranteed deviation
(`quad_cpp_guarantee`: 2/512 = 1/256 px for quads vs 1/1024), i.e. ~0.99/255 of coverage
per unit edge length: it would put the flattening on the same order as the 8-bit
quantum, which T20 avoided on purpose. -/
theorem steps_real_quarter_tol (d tol : ℝ) (htol : 0 < tol) (hd : 0 ≤ d) :
    Real.sqrt (d / (4 * tol)) = Real.sqrt (d / tol) / 2 := by
  have : d / (4 * tol) = (d / tol) / 2 ^ 2 := by field_simp; norm_num
  rw [this, Real.sqrt_div' _ (by positivity), Real.sqrt_sq (by norm_num)]

end VfeReal.Flatten

#print axioms VfeReal.Flatten.quad_piece_identity
#print axioms VfeReal.Flatten.quad_whole_dev_tight
#print axioms VfeReal.Flatten.quad_dev_tight
#print axioms VfeReal.Flatten.quad_polyline_hausdorff
#print axioms VfeReal.Flatten.quad_piece_bound
#print axioms VfeReal.Flatten.steps_sq_ge
#print axioms VfeReal.Flatten.steps_ok
#print axioms VfeReal.Flatten.quad_cpp_stepsFor
#print axioms VfeReal.Flatten.quad_cpp_guarantee
#print axioms VfeReal.Flatten.quad_corrected_guarantee
#print axioms VfeReal.Flatten.cubic_piece_identity
#print axioms VfeReal.Flatten.cubic_piece_bound
#print axioms VfeReal.Flatten.cubic_cpp_guarantee
#print axioms VfeReal.Flatten.steps_real_quarter_tol
