module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.BigOperators

/-! # Multiset coefficients

`((K, m)) = C(K + m - 1, m)`, the number of multisets of size `m` on `K` elements, satisfies
`(K - 1)! ((K, m)) = (m + 1)(m + 2) ⋯ (m + K - 1)`. So `((K, m)) ≤ (m + 1)^(K - 1)`
(`Nat.multichoose_le_succ_pow`), and for `K ≥ 1`
`(K - 1) ln(m + 1) - ln (K - 1)! ≤ ln ((K, m)) ≤ (K - 1) ln(m + K - 1) - ln (K - 1)!`
(`Real.log_multichoose_bounds`). -/

@[expose] public section

namespace Nat

/-- `((K, m)) > 0` for `K > 0`. -/
theorem multichoose_pos {K : ℕ} (hK : 0 < K) (m : ℕ) : 0 < K.multichoose m := by
  rw [multichoose_eq]
  exact choose_pos (by omega)

/-- `(K - 1)! ((K, m)) = (m + 1)(m + 2) ⋯ (m + K - 1)`, written with `K = L + 1`. -/
theorem factorial_mul_multichoose_succ (L m : ℕ) :
    L.factorial * (L + 1).multichoose m = (m + 1).ascFactorial L := by
  rw [ascFactorial_eq_factorial_mul_choose, multichoose_eq,
    show L + 1 + m - 1 = m + L by omega, choose_symm_add]

/-- `((K, m)) ≤ (m + 1)^(K - 1)`: each factor `(m + j)/j` of `((K, m))` is at most `m + 1`. -/
theorem multichoose_le_succ_pow (K m : ℕ) : K.multichoose m ≤ (m + 1) ^ (K - 1) := by
  rcases K with _ | L
  · rcases m with _ | m <;> simp [multichoose_zero_succ]
  · have h := ascFactorial_le_factorial_mul_pow (m + 1) L
    rw [← factorial_mul_multichoose_succ] at h
    simpa using Nat.le_of_mul_le_mul_left h L.factorial_pos

end Nat

namespace Real

/-- `(K - 1) ln(m + 1) - ln (K - 1)! ≤ ln ((K, m)) ≤ (K - 1) ln(m + K - 1) - ln (K - 1)!` for
`K ≥ 1`. -/
theorem log_multichoose_bounds {K : ℕ} (hK : 1 ≤ K) (m : ℕ) :
    ((K - 1 : ℕ) : ℝ) * log (m + 1) - log (K - 1).factorial ≤ log (K.multichoose m) ∧
      log (K.multichoose m) ≤
        ((K - 1 : ℕ) : ℝ) * log ((m + K - 1 : ℕ) : ℝ) - log (K - 1).factorial := by
  obtain ⟨L, rfl⟩ : ∃ L, K = L + 1 := ⟨K - 1, by omega⟩
  simp only [Nat.add_sub_cancel, show m + (L + 1) - 1 = m + L by omega]
  have hfac : (0 : ℝ) < L.factorial := by exact_mod_cast L.factorial_pos
  have hC : (0 : ℝ) < (L + 1).multichoose m := by exact_mod_cast Nat.multichoose_pos L.succ_pos m
  have hlog : log L.factorial + log ((L + 1).multichoose m) = log ((m + 1).ascFactorial L) := by
    rw [← log_mul hfac.ne' hC.ne', ← Nat.cast_mul, Nat.factorial_mul_multichoose_succ]
  have hlo : ((m + 1) ^ L : ℝ) ≤ (m + 1).ascFactorial L := by
    exact_mod_cast Nat.pow_succ_le_ascFactorial (m + 1) L
  have hhi : ((m + 1).ascFactorial L : ℝ) ≤ ((m + L : ℕ) : ℝ) ^ L := by
    exact_mod_cast Nat.ascFactorial_le_pow_add m L
  have hpos : (0 : ℝ) < (m + 1) ^ L := by positivity
  have h1 := log_le_log hpos hlo
  have h2 := log_le_log (hpos.trans_le hlo) hhi
  rw [log_pow] at h1 h2
  constructor <;> linarith

/-- `ln ((K, m)) ≤ (K - 1) ln(m + 1)`. -/
theorem log_multichoose_le (K m : ℕ) :
    log (K.multichoose m) ≤ ((K - 1 : ℕ) : ℝ) * log (m + 1) := by
  rcases (K.multichoose m).eq_zero_or_pos with h | h
  · rw [h, Nat.cast_zero, log_zero]
    exact mul_nonneg (Nat.cast_nonneg _) (log_nonneg (by simp))
  · rw [← log_pow]
    exact log_le_log (by exact_mod_cast h) (by exact_mod_cast Nat.multichoose_le_succ_pow K m)

end Real
