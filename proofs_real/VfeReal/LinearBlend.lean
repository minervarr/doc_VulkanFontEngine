import VfeReal.PhasePlacement

/-!
# L6 - Linear-light blend with 8-bit versus 16-bit coverage (model over the reals)

Lean proves the MODEL: coverage and colours are real numbers in [0,1]; quantisation is
"round to nearest of N levels" with exact arithmetic. The C++ it models:

* `shaders_src/text_frag.slang` `compositeCoverage` (LINEAR_SURFACE = 1): the source is
  `srgbToLinear(colour) * cov`, the pipeline adds `dst * (1 - cov)` in linear light (hardware
  decode of the sRGB view) and encodes on store. Same formula, CPU copy tested at
  `Vk_Canvas_Lb_LAW/core/text/text_cover.hh:43` `textCoverLinear`.
* The atlas stores coverage as R8 (`a/255`) or R16 (`b/65535`, T28 / `docs/baseline/blend_T28.txt`).

Measurements that cover the gap (`docs/baseline/blend_T28.txt`, final sRGB level error against
the exact-coverage blend; NOT the same thing as the pure quantisation error, see FINDING):
black on white 8 bit: max 6.62; 16 bit: 0.88. White on black 6.53 / 0.90. Gray 40 on 220
1.45 / 0.31. `r16_check_T31.txt`: "filtered R16 vs filtered R8 worst 0.872 /255".

What is NOT proved: that the sRGB encode is globally 12.92-Lipschitz (it needs `rpow`
derivative bounds; it is an input hypothesis `hg` here, proved only on the linear toe) and the
float rounding of the GPU blend / output byte (up to 1/2 level more).

FINDING: the plan wants "quantisation <= 1/510 and 1/131070 of the blend range". Proved
(`blend_err_q8/q16`). But the sRGB encode amplifies by up to 12.92 at the dark end:
final bytes <= 6.46 * range (8 bit) and 0.0251 * range (16 bit). The measured 8-bit max (6.62) is
about that, so 8-bit is explained by quantisation; the measured 16-bit max (0.88) is 35 times
the quantisation bound, so it is NOT quantisation: it comes from the engine's coverage differing
from the exact reference (flattening, fixed-point area), which `blend_err_with_engine_err`
bounds with an extra eps: eps ~ 0.88/(255*12.92) = 2.7e-4 (0.069/255).
-/

namespace VfeReal.LinearBlend
open VfeReal.PhasePlacement

/-- Blend in linear light of destination `D` and text `T` with coverage `c`
(`text_frag.slang` `compositeCoverage`, `text_cover.hh:43`). -/
def blend (D T c : ℝ) : ℝ := (1 - c) * D + c * T

/-- Quantise coverage to `N` levels, nearest (`N = 255`: R8, `N = 65535`: R16). -/
noncomputable def q (N : ℕ) (c : ℝ) : ℝ := (rnd ((N : ℝ) * c) : ℝ) / N

theorem q_err (N : ℕ) (hN : 0 < N) (c : ℝ) : |q N c - c| ≤ 1 / (2 * N) := by
  have := PhasePlacement.phase_quant_err N hN c
  unfold q; rw [abs_sub_comm]; exact this

/-- Nearest: no integer level `k/N` is closer to `c` than the quantised one.
Models R8/R16 coverage upload (`raster_font_test` "16-bit coverage"). -/
theorem rnd_nearest (y : ℝ) (k : ℤ) : |(rnd y : ℝ) - y| ≤ |(k : ℝ) - y| := by
  have h1 := Int.floor_le (y + 1 / 2)
  have h2 := Int.lt_floor_add_one (y + 1 / 2)
  unfold rnd
  set m := ⌊y + 1 / 2⌋ with hm
  have hr : |(m : ℝ) - y| ≤ 1 / 2 := by rw [abs_le]; constructor <;> linarith
  rcases lt_trichotomy k m with hk | hk | hk
  · have : (k : ℝ) + 1 ≤ m := by exact_mod_cast hk
    have : (1 : ℝ) / 2 ≤ y - k := by linarith
    have := neg_abs_le ((k : ℝ) - y)
    have := abs_sub_comm (k : ℝ) y
    have := le_abs_self (y - k)
    linarith
  · rw [hk]
  · have : (m : ℝ) + 1 ≤ k := by exact_mod_cast hk
    have := le_abs_self ((k : ℝ) - y)
    linarith

/-- Coverage monotone: a higher true coverage never quantises lower (`Int.floor` monotone).
Models R8/R16 baking. -/
theorem q_mono (N : ℕ) (hN : 0 < N) {c c' : ℝ} (h : c ≤ c') : q N c ≤ q N c' := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  unfold q rnd
  apply div_le_div_of_nonneg_right _ hN'.le
  exact_mod_cast Int.floor_le_floor (by nlinarith)

/-- The 8-bit levels are exactly 16-bit levels: `a/255 = (257 a)/65535`
(65535 = 257 * 255). Hence R16 can store every R8 value without error. -/
theorem grid_8_in_16 (a : ℤ) : (a : ℝ) / 255 = ((257 * a : ℤ) : ℝ) / 65535 := by
  push_cast; ring

/-- Because the 8-bit grid sits inside the 16-bit grid and rounding is to nearest, 16-bit
coverage is never farther from the true coverage than 8-bit coverage. -/
theorem q16_le_q8_err (c : ℝ) : |q 65535 c - c| ≤ |q 255 c - c| := by
  have h := rnd_nearest ((65535 : ℕ) * c) (257 * rnd ((255 : ℕ) * c))
  unfold q
  have e1 : ((rnd (((65535 : ℕ) : ℝ) * c) : ℝ)) / ((65535 : ℕ) : ℝ) - c
      = (((rnd (((65535 : ℕ) : ℝ) * c) : ℝ)) - ((65535 : ℕ) : ℝ) * c) / ((65535 : ℕ) : ℝ) := by
    field_simp
  have e2 : ((rnd (((255 : ℕ) : ℝ) * c) : ℝ)) / ((255 : ℕ) : ℝ) - c
      = ((((257 * rnd (((255 : ℕ) : ℝ) * c) : ℤ) : ℝ)) - ((65535 : ℕ) : ℝ) * c) / ((65535 : ℕ) : ℝ) := by
    push_cast; field_simp; ring
  rw [e1, e2, abs_div, abs_div]
  gcongr

/-- Exact blend error from a coverage error: `|blend c' - blend c| = |c' - c| |T - D|`.
Models `text_frag.slang` `compositeCoverage` / `text_cover.hh:43`. Gap: `blend_T28.txt`. -/
theorem blend_diff (D T c c' : ℝ) : |blend D T c' - blend D T c| = |c' - c| * |T - D| := by
  unfold blend
  rw [← abs_mul]; congr 1; ring

/-- 8-bit coverage: linear-light error `<= |T-D|/510` (<= 1/510 of the blend range).
Models R8 atlas + `compositeCoverage`. Gap: `blend_T28.txt` 8-bit rows (see `final_byte_bound`). -/
theorem blend_err_q8 (D T c : ℝ) : |blend D T (q 255 c) - blend D T c| ≤ |T - D| / 510 := by
  rw [blend_diff]
  have := q_err 255 (by norm_num) c
  have h0 := abs_nonneg (T - D)
  calc |q 255 c - c| * |T - D| ≤ (1 / (2 * ((255 : ℕ) : ℝ))) * |T - D| := by gcongr
    _ = |T - D| / 510 := by push_cast; ring

/-- 16-bit coverage: linear-light error `<= |T-D|/131070`. Models R16 atlas
(`blend_T28.txt` 16-bit rows). -/
theorem blend_err_q16 (D T c : ℝ) : |blend D T (q 65535 c) - blend D T c| ≤ |T - D| / 131070 := by
  rw [blend_diff]
  have := q_err 65535 (by norm_num) c
  have h0 := abs_nonneg (T - D)
  calc |q 65535 c - c| * |T - D| ≤ (1 / (2 * ((65535 : ℕ) : ℝ))) * |T - D| := by gcongr
    _ = |T - D| / 131070 := by push_cast; ring

/-- With colours in [0,1] the range `|T-D|` is at most 1, so the error is `<= 1/510` and
`<= 1/131070` of full scale. -/
theorem blend_err_full_scale (D T c : ℝ) (hD0 : 0 ≤ D) (hD1 : D ≤ 1) (hT0 : 0 ≤ T) (hT1 : T ≤ 1) :
    |blend D T (q 255 c) - blend D T c| ≤ 1 / 510 ∧
    |blend D T (q 65535 c) - blend D T c| ≤ 1 / 131070 := by
  have hr : |T - D| ≤ 1 := by rw [abs_le]; constructor <;> linarith
  constructor
  · exact (blend_err_q8 D T c).trans (by linarith)
  · exact (blend_err_q16 D T c).trans (by linarith)

/-- The 16-bit blend error is never larger than the 8-bit one (same colours). -/
theorem blend_err_q16_le_q8 (D T c : ℝ) :
    |blend D T (q 65535 c) - blend D T c| ≤ |blend D T (q 255 c) - blend D T c| := by
  rw [blend_diff, blend_diff]
  exact mul_le_mul_of_nonneg_right (q16_le_q8_err c) (abs_nonneg _)

/-- Blend is monotone in coverage: increasing if `T >= D` (text lighter than page),
decreasing otherwise. (The plan says "monotone"; the direction depends on the colours.) -/
theorem blend_mono (D T : ℝ) (h : D ≤ T) {c c' : ℝ} (hc : c ≤ c') : blend D T c ≤ blend D T c' := by
  unfold blend; nlinarith
theorem blend_anti (D T : ℝ) (h : T ≤ D) {c c' : ℝ} (hc : c ≤ c') : blend D T c' ≤ blend D T c := by
  unfold blend; nlinarith

/-- Whole pipeline monotone: true coverage up implies (quantised) blended value up (T >= D),
for both N = 255 and 65535. So quantising never creates a reversal of ordering between
two pixels' coverage. -/
theorem pipeline_mono (N : ℕ) (hN : 0 < N) (D T : ℝ) (h : D ≤ T) {c c' : ℝ} (hc : c ≤ c') :
    blend D T (q N c) ≤ blend D T (q N c') :=
  blend_mono D T h (q_mono N hN hc)

/-- Final byte: if the sRGB encode `g` is K-Lipschitz (hypothesis `hg`), then the final byte
(255 g(.)) differs by at most `255 K |T-D| / 510 = K|T-D|/2` (8 bit) and
`K |T-D| / (2*257)` (16 bit). K = 12.92 gives 6.46 and 0.02513 levels per unit range.
Gap: `blend_T28.txt` (6.62 and 0.88 measured: see `blend_err_with_engine_err`). -/
theorem final_byte_bound (g : ℝ → ℝ) (K : ℝ) (hK : 0 ≤ K)
    (hg : ∀ x y : ℝ, |g x - g y| ≤ K * |x - y|) (D T c : ℝ) :
    |255 * g (blend D T (q 255 c)) - 255 * g (blend D T c)| ≤ K * |T - D| / 2 ∧
    |255 * g (blend D T (q 65535 c)) - 255 * g (blend D T c)| ≤ K * |T - D| / (2 * 257) := by
  have e : ∀ x y : ℝ, |255 * g x - 255 * g y| = 255 * |g x - g y| := by
    intro x y; rw [← mul_sub, abs_mul]; norm_num
  constructor
  · rw [e]
    calc 255 * |g (blend D T (q 255 c)) - g (blend D T c)|
        ≤ 255 * (K * |blend D T (q 255 c) - blend D T c|) := by gcongr; exact hg _ _
      _ ≤ 255 * (K * (|T - D| / 510)) := by gcongr; exact blend_err_q8 D T c
      _ = K * |T - D| / 2 := by ring
  · rw [e]
    calc 255 * |g (blend D T (q 65535 c)) - g (blend D T c)|
        ≤ 255 * (K * |blend D T (q 65535 c) - blend D T c|) := by gcongr; exact hg _ _
      _ ≤ 255 * (K * (|T - D| / 131070)) := by gcongr; exact blend_err_q16 D T c
      _ = K * |T - D| / (2 * 257) := by ring

/-- With the engine's own coverage `ce` differing from the exact one `c` by at most `eps`
(flattening, fixed-point area: the gap measured in `exact_T22.txt`), then quantised to N
levels, the blend error is `<= (1/(2N) + eps) |T-D|`. Explains why the measured 16-bit
error (0.88 levels) is far above the quantisation term (0.025): eps dominates. -/
theorem blend_err_with_engine_err (N : ℕ) (hN : 0 < N) (D T c ce eps : ℝ)
    (he : |ce - c| ≤ eps) :
    |blend D T (q N ce) - blend D T c| ≤ (1 / (2 * N) + eps) * |T - D| := by
  rw [blend_diff]
  have h1 := q_err N hN ce
  have : |q N ce - c| ≤ 1 / (2 * N) + eps := by
    calc |q N ce - c| = |(q N ce - ce) + (ce - c)| := by ring_nf
      _ ≤ |q N ce - ce| + |ce - c| := abs_add_le _ _
      _ ≤ _ := by linarith
  gcongr

/-- sRGB encode toe (`c <= 0.0031308`, `text_frag.slang` `linearToSrgb`,
`text_cover.hh:34`) is exactly 12.92-Lipschitz: this is where the dark-end amplification
(white on black, black on white at coverage near 0 or 1) happens. The power segment is
NOT proved (needs rpow derivative bounds); the hand value of its slope at the junction is
about 12.7 <= 12.92. -/
theorem srgb_toe_lipschitz (x y : ℝ) : |12.92 * x - 12.92 * y| = 12.92 * |x - y| := by
  rw [← mul_sub, abs_mul]; norm_num

end VfeReal.LinearBlend

#print axioms VfeReal.LinearBlend.q_err
#print axioms VfeReal.LinearBlend.rnd_nearest
#print axioms VfeReal.LinearBlend.q_mono
#print axioms VfeReal.LinearBlend.grid_8_in_16
#print axioms VfeReal.LinearBlend.q16_le_q8_err
#print axioms VfeReal.LinearBlend.blend_diff
#print axioms VfeReal.LinearBlend.blend_err_q8
#print axioms VfeReal.LinearBlend.blend_err_q16
#print axioms VfeReal.LinearBlend.blend_err_full_scale
#print axioms VfeReal.LinearBlend.blend_err_q16_le_q8
#print axioms VfeReal.LinearBlend.blend_mono
#print axioms VfeReal.LinearBlend.blend_anti
#print axioms VfeReal.LinearBlend.pipeline_mono
#print axioms VfeReal.LinearBlend.final_byte_bound
#print axioms VfeReal.LinearBlend.blend_err_with_engine_err
#print axioms VfeReal.LinearBlend.srgb_toe_lipschitz
