module

public import Mathlib.Analysis.SpecialFunctions.Stirling

/-! # Bounds on `ln n!`

For `n ≥ 1`, `ln n! = n ln n - n + (ln n)/2 + c_n` with `ln(2π)/2 ≤ c_n ≤ 1`: the lower bound is
`Stirling.le_log_factorial_stirling`, and the upper bound (`Stirling.log_factorial_le_stirling`)
holds because Stirling's sequence `n!/(√(2n) (n/e)^n)` decreases from its value `e/√2` at `n = 1`.
For every `n`, `0 ≤ ln n! - (n ln n - n) ≤ ln(n + 1) + 1`. -/

@[expose] public section

open Real

namespace Stirling

/-- `ln n! ≤ n ln n - n + (ln n)/2 + 1` for `n ≥ 1`. -/
theorem log_factorial_le_stirling {n : ℕ} (hn : n ≠ 0) :
    log n.factorial ≤ n * log n - n + log n / 2 + 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  have h := log_le_log (stirlingSeq'_pos m) (stirlingSeq'_antitone (Nat.zero_le m))
  have hn' : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  simp only [Function.comp_apply] at h
  rw [log_stirlingSeq_formula, stirlingSeq_one, log_div (exp_pos 1).ne' (by positivity), log_exp,
    log_sqrt (by norm_num), log_mul (by norm_num) hn'.ne', log_div hn'.ne' (exp_pos 1).ne',
    log_exp] at h
  linarith

/-- `0 ≤ ln n! - (n ln n - n) ≤ ln(n + 1) + 1` for every `n`: the error of Stirling's approximation
`ln n! ≈ n ln n - n`. -/
theorem log_factorial_sub_nonneg_le (n : ℕ) :
    0 ≤ log n.factorial - (n * log n - n) ∧
      log n.factorial - (n * log n - n) ≤ log (n + 1) + 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h1 := le_log_factorial_stirling hn.ne'
  have h2 := log_factorial_le_stirling hn.ne'
  have h3 := log_nonneg hn1
  have h4 : 0 ≤ log (2 * π) := log_nonneg (by linarith [two_le_pi])
  have h5 : log n ≤ log (n + 1) := log_le_log (by linarith) (by linarith)
  constructor <;> linarith

end Stirling
