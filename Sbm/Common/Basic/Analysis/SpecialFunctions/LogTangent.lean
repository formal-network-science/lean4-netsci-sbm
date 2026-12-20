module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! # The tangent line of the logarithm

The logarithm lies below its tangent lines: `log x ≤ log y + (x - y) / y` for `x, y > 0`. -/

@[expose] public section

namespace Real

/-- The tangent line of the logarithm at `y > 0` lies above it: `log x ≤ log y + (x - y) / y`
for `x > 0`. -/
theorem log_le_log_add_sub_div {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    Real.log x ≤ Real.log y + (x - y) / y := by
  have h := Real.log_le_sub_one_of_pos (div_pos hx hy)
  rw [Real.log_div hx.ne' hy.ne'] at h
  have e : x / y - 1 = (x - y) / y := by field_simp
  linarith

end Real
