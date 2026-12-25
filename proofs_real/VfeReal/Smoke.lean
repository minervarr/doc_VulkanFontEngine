import Mathlib.Data.Real.Basic
import Mathlib.Tactic
/-! Smoke test of the Mathlib-based proof project (real-number models). Models nothing in the engine. -/
namespace VfeReal
theorem smoke (x : ℝ) : x ^ 2 ≥ 0 := sq_nonneg x
end VfeReal
#print axioms VfeReal.smoke
