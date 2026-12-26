module

public import NetSciSbm.ForMathlib.Combinatorics.MethodOfTypes
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy

/-! # Binomial coefficients and the binary entropy

`M H(m/M) - ln (M + 1) ≤ ln C(M, m) ≤ M H(m/M)`, with `H` the binary entropy in nats: the method of
types (`Real.log_multinomial_bounds`) for two classes, of sizes `m` and `M - m`, whose types number
`((2, M)) = M + 1`. -/

@[expose] public section

namespace Real

/-- `ln C(M, m) ≤ M H(m/M) ≤ ln C(M, m) + ln (M + 1)`. -/
private theorem log_choose_bounds {M m : ℕ} (h : m ≤ M) :
    log (M.choose m) ≤ M * binEntropy (m / M) ∧
      M * binEntropy (m / M) ≤ log (M + 1) + log (M.choose m) := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · obtain rfl := Nat.le_zero.1 h
    simp
  set f : Bool → ℕ := fun x => if x then m else M - m with hf
  have hsum : ∑ x, f x = M := by
    rw [Fintype.sum_bool]
    simp only [hf, ite_true, Bool.false_eq_true, ite_false]
    omega
  have hmul : Nat.multinomial Finset.univ f = M.choose m := by
    rw [show (Finset.univ : Finset Bool) = {true, false} from rfl,
      Nat.binomial_eq_choose (by decide)]
    simp only [hf, ite_true, Bool.false_eq_true, ite_false]
    rw [Nat.add_sub_cancel' h]
  have hent : (M : ℝ) * binEntropy (m / M) = M * log M - ∑ x, (f x : ℝ) * log (f x) := by
    rw [← mul_sum_negMulLog_div_eq Finset.univ f hsum, Fintype.sum_bool,
      binEntropy_eq_negMulLog_add_negMulLog_one_sub]
    simp only [hf, ite_true, Bool.false_eq_true, ite_false]
    rw [Nat.cast_sub h, sub_div, div_self (by exact_mod_cast hM.ne')]
  have hb := log_multinomial_bounds Finset.univ f hsum
  rw [hmul, Finset.card_univ, Fintype.card_bool, Nat.multichoose_two, Nat.cast_add_one] at hb
  constructor <;> linarith [hb.1, hb.2]

/-- `ln C(M, m) ≤ M H(m / M)`. -/
theorem log_choose_le_mul_binEntropy {M m : ℕ} (h : m ≤ M) :
    log (M.choose m) ≤ M * binEntropy (m / M) :=
  (log_choose_bounds h).1

/-- `M H(m / M) - ln (M + 1) ≤ ln C(M, m)`. -/
theorem mul_binEntropy_sub_log_le_log_choose {M m : ℕ} (h : m ≤ M) :
    M * binEntropy (m / M) - log (M + 1) ≤ log (M.choose m) := by
  linarith [(log_choose_bounds h).2]

end Real
