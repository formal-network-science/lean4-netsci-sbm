module

public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Data.Nat.Choose.Basic

/-! # The binary entropy: series and bounds for binomial coefficients

* The series `H(x) = -x ln x + x - ∑_{l ≥ 1} x^{l+1} / (l (l+1))` on `[0, 1]`, which converges
  exactly when `x ≤ 1`, with `x²/2 ≤ ∑_{l ≥ 1} x^{l+1}/(l(l+1)) ≤ x²`.
* The alternating series `(1 + x) ln (1 + x) = x + ∑_{l ≥ 1} (-1)^{l+1} x^{l+1} / (l (l+1))` on
  `[0, 1]`, whose sum lies in `[0, x²/2]`.
* The bounds `M H(m/M) - ln (M + 1) ≤ ln C(M, m) ≤ M H(m/M)`.

The sums over `l ≥ 1` are written over `l ≥ 0` with `l + 1` for `l`. -/

@[expose] public section

namespace Real

/-- `H(x) = -x ln x + x - ∑_{l ≥ 1} x^{l+1} / (l (l+1))` for `0 ≤ x ≤ 1`. -/
theorem hasSum_pow_div_mul_add_one_binEntropy {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    HasSum (fun l : ℕ => x ^ (l + 2) / ((l + 1) * (l + 2)))
      (-x * log x + x - binEntropy x) := by
  sorry

/-- For `x ≥ 0`, the series `∑_{l ≥ 1} x^{l+1} / (l (l+1))` converges exactly when `x ≤ 1`. -/
theorem summable_pow_div_mul_add_one_iff {x : ℝ} (h0 : 0 ≤ x) :
    Summable (fun l : ℕ => x ^ (l + 2) / ((l + 1) * (l + 2))) ↔ x ≤ 1 := by
  sorry

/-- `∑_{l ≥ 1} x^{l+1} / (l (l+1)) ≤ x²` for `0 ≤ x ≤ 1`. -/
theorem tsum_pow_div_mul_add_one_le {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    ∑' l : ℕ, x ^ (l + 2) / ((l + 1) * (l + 2)) ≤ x ^ 2 := by
  sorry

/-- `x²/2 ≤ ∑_{l ≥ 1} x^{l+1} / (l (l+1))` for `0 ≤ x ≤ 1`. -/
theorem le_tsum_pow_div_mul_add_one {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    x ^ 2 / 2 ≤ ∑' l : ℕ, x ^ (l + 2) / ((l + 1) * (l + 2)) := by
  sorry

/-- `(1 + x) ln (1 + x) - x = ∑_{l ≥ 1} (-1)^{l+1} x^{l+1} / (l (l+1))` for `0 ≤ x ≤ 1`. -/
theorem hasSum_neg_one_pow_mul_pow_div_mul_add_one {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    HasSum (fun l : ℕ => (-1) ^ l * x ^ (l + 2) / ((l + 1) * (l + 2)))
      ((1 + x) * log (1 + x) - x) := by
  sorry

/-- The alternating sum `∑_{l ≥ 1} (-1)^{l+1} x^{l+1} / (l (l+1))` lies in `[0, x²/2]` for
`0 ≤ x ≤ 1`. -/
theorem tsum_neg_one_pow_mul_pow_div_mul_add_one_mem {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    0 ≤ ∑' l : ℕ, (-1) ^ l * x ^ (l + 2) / ((l + 1) * (l + 2)) ∧
      ∑' l : ℕ, (-1) ^ l * x ^ (l + 2) / ((l + 1) * (l + 2)) ≤ x ^ 2 / 2 := by
  sorry

/-- `ln C(M, m) ≤ M H(m / M)`. -/
theorem log_choose_le_mul_binEntropy {M m : ℕ} (h : m ≤ M) :
    log (M.choose m) ≤ M * binEntropy (m / M) := by
  sorry

/-- `M H(m / M) - ln (M + 1) ≤ ln C(M, m)`. -/
theorem mul_binEntropy_sub_log_le_log_choose {M m : ℕ} (h : m ≤ M) :
    M * binEntropy (m / M) - log (M + 1) ≤ log (M.choose m) := by
  sorry

/-- `t ↦ t H(m / t)` is monotone on `[m, ∞)`. -/
theorem mul_binEntropy_div_le_mul_binEntropy_div {m t u : ℝ} (hm : 0 ≤ m) (hmt : m ≤ t)
    (htu : t ≤ u) : t * binEntropy (m / t) ≤ u * binEntropy (m / u) := by
  sorry

end Real
