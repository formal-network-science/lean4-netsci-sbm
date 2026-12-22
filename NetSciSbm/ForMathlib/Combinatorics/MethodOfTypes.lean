module

public import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Data.Nat.Choose.Multinomial
import NetSciSbm.ForMathlib.Combinatorics.Multichoose

/-! # The method of types: multinomial coefficients and entropy

For counts `f_i` with sum `S = ∑ f_i` over a finite set `s`, the multinomial coefficient
`S!/∏ f_i!` satisfies `S!/∏ f_i! ⋅ ∏ f_i^{f_i} ≤ S^S ≤ ((#s, S)) ⋅ S!/∏ f_i! ⋅ ∏ f_i^{f_i}`
(`Nat.multinomial_mul_prod_pow_le`, `Nat.pow_le_multichoose_mul_multinomial`): in the multinomial
expansion of `(∑ f_i)^S`, which has `((#s, S))` terms, the term of `f` is the largest. In
logarithms, with the entropy `H = ∑ -p_i ln p_i` of the type `p_i = f_i/S`,

`S H - ln ((#s, S)) ≤ ln (S!/∏ f_i!) ≤ S H`

(`Finset.log_multinomial_le_mul_entropy`, `Finset.mul_entropy_le_log_multinomial_add`; Csiszár and
Körner; Cover and Thomas, *Elements of Information Theory*, Theorem 11.1.3, with the number of types
`((#s, S))` in place of its bound `(S + 1)^{#s}`). -/

@[expose] public section

open Finset

variable {ι : Type*}

/-- The tuples on `s` with sum `m`, zero outside `s`, number `((#s, m))`. -/
theorem Finset.card_piAntidiag_nat_eq_multichoose [DecidableEq ι] (s : Finset ι) (m : ℕ) :
    #(s.piAntidiag m) = (#s).multichoose m := by
  rw [← card_finsuppAntidiag_nat_eq_multichoose, finsuppAntidiag, card_map, card_attach]

namespace Nat

/-- `n! n^m ≤ m! n^n` for all `n` and `m`, that is `n^m/m! ≤ n^n/n!`: the terms of the exponential
series of `e^n` are largest at `m = n`. -/
theorem factorial_mul_pow_le_factorial_mul_pow (n m : ℕ) :
    n.factorial * n ^ m ≤ m.factorial * n ^ n := by
  rcases le_total n m with h | h
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    have h1 := Nat.factorial_mul_pow_sub_le_factorial h
    rw [Nat.add_sub_cancel_left] at h1
    calc n.factorial * n ^ (n + d) = n.factorial * n ^ d * n ^ n := by ring
      _ ≤ (n + d).factorial * n ^ n := by gcongr
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    have h1 := Nat.factorial_mul_descFactorial (Nat.le_add_left d m)
    rw [Nat.add_sub_cancel] at h1
    calc (m + d).factorial * (m + d) ^ m
        = m.factorial * (m + d).descFactorial d * (m + d) ^ m := by rw [h1]
      _ ≤ m.factorial * (m + d) ^ d * (m + d) ^ m := by
          gcongr; exact Nat.descFactorial_le_pow _ _
      _ = m.factorial * (m + d) ^ (m + d) := by ring

/-- **The method of types**, upper bound: `(∑ f)!/∏ f_i! ⋅ ∏ f_i^{f_i} ≤ (∑ f)^{∑ f}`, the term
of `f` in the multinomial expansion of `(∑ f_i)^{∑ f}`. -/
theorem multinomial_mul_prod_pow_le (s : Finset ι) (f : ι → ℕ) :
    multinomial s f * ∏ i ∈ s, f i ^ f i ≤ (∑ i ∈ s, f i) ^ ∑ i ∈ s, f i := by
  classical
  let g : ι → ℕ := fun i => if i ∈ s then f i else 0
  have hg : ∀ i ∈ s, g i = f i := fun i hi => by simp [g, hi]
  have hmem : g ∈ s.piAntidiag (∑ i ∈ s, f i) :=
    mem_piAntidiag.2 ⟨sum_congr rfl hg, fun i hi => by_contra fun h => hi (by simp [g, h])⟩
  have h := single_le_sum (f := fun k => multinomial s k * ∏ i ∈ s, f i ^ k i)
    (fun _ _ => Nat.zero_le _) hmem
  have hprod : ∏ i ∈ s, f i ^ g i = ∏ i ∈ s, f i ^ f i :=
    prod_congr rfl fun i hi => by rw [hg i hi]
  rw [sum_pow_eq_sum_piAntidiag]
  simpa only [multinomial_congr hg, hprod, Nat.cast_id] using h

/-- **The method of types**, lower bound: `(∑ f)^{∑ f} ≤ ((#s, ∑ f)) ⋅ (∑ f)!/∏ f_i! ⋅ ∏ f_i^{f_i}`:
each of the `((#s, ∑ f))` terms of the multinomial expansion of `(∑ f_i)^{∑ f}` is at most the term
of `f` (`Nat.factorial_mul_pow_le_factorial_mul_pow`). -/
theorem pow_le_multichoose_mul_multinomial (s : Finset ι) (f : ι → ℕ) :
    (∑ i ∈ s, f i) ^ ∑ i ∈ s, f i ≤
      (#s).multichoose (∑ i ∈ s, f i) * (multinomial s f * ∏ i ∈ s, f i ^ f i) := by
  classical
  rw [sum_pow_eq_sum_piAntidiag, ← card_piAntidiag_nat_eq_multichoose, ← smul_eq_mul]
  refine sum_le_card_nsmul _ _ _ fun k hk => ?_
  have hkS : ∑ i ∈ s, k i = ∑ i ∈ s, f i := (mem_piAntidiag.1 hk).1
  refine Nat.le_of_mul_le_mul_right ?_
    (show 0 < (∏ i ∈ s, (k i).factorial) * ∏ i ∈ s, (f i).factorial by positivity)
  have hk := multinomial_spec s k
  rw [hkS, ← multinomial_spec s f] at hk
  calc (multinomial s k * ∏ i ∈ s, f i ^ k i) *
        ((∏ i ∈ s, (k i).factorial) * ∏ i ∈ s, (f i).factorial)
      = ((∏ i ∈ s, (k i).factorial) * multinomial s k) *
          ∏ i ∈ s, ((f i).factorial * f i ^ k i) := by
        rw [prod_mul_distrib]; ring
    _ ≤ ((∏ i ∈ s, (k i).factorial) * multinomial s k) *
          ∏ i ∈ s, ((k i).factorial * f i ^ f i) := by
        exact Nat.mul_le_mul_left _ (prod_le_prod₀ (fun i _ => Nat.zero_le _)
          fun i _ => factorial_mul_pow_le_factorial_mul_pow (f i) (k i))
    _ = _ := by rw [hk, prod_mul_distrib]; ring

end Nat

namespace Real

/-- `S ∑ -p_i ln p_i = S ln S - ∑ f_i ln f_i` for `p_i = f_i/S` and `S = ∑ f_i`. -/
theorem mul_sum_negMulLog_div_eq (s : Finset ι) (f : ι → ℕ) {S : ℕ} (hS : ∑ i ∈ s, f i = S) :
    (S : ℝ) * ∑ i ∈ s, negMulLog ((f i : ℝ) / S) = S * log S - ∑ i ∈ s, (f i : ℝ) * log (f i) := by
  rcases Nat.eq_zero_or_pos S with rfl | hS0
  · have h0 : ∑ i ∈ s, (f i : ℝ) * log (f i) = 0 :=
      sum_eq_zero fun i hi => by simp [sum_eq_zero_iff.1 hS i hi]
    simp [h0]
  have hsum : ∑ i ∈ s, (f i : ℝ) = S := by exact_mod_cast hS
  have hS' : (S : ℝ) ≠ 0 := by positivity
  rw [mul_sum, ← hsum, sum_mul, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rcases Nat.eq_zero_or_pos (f i) with h0 | h0
  · simp [h0]
  · rw [hsum, negMulLog, log_div (by positivity) hS']
    field_simp
    ring

/-- `ln ∏ f_i^{f_i} = ∑ f_i ln f_i`. -/
theorem log_prod_pow_self (s : Finset ι) (f : ι → ℕ) :
    log (∏ i ∈ s, ((f i : ℝ) ^ f i)) = ∑ i ∈ s, (f i : ℝ) * log (f i) := by
  rw [log_prod fun i _ => by exact_mod_cast (Nat.pow_self_pos (n := f i)).ne']
  exact sum_congr rfl fun i _ => log_pow _ _

/-- The method of types in logarithms: with `S = ∑ f_i`,
`ln (S!/∏ f_i!) + ∑ f_i ln f_i ≤ S ln S ≤ ln ((#s, S)) + ln (S!/∏ f_i!) + ∑ f_i ln f_i`. -/
theorem log_multinomial_bounds (s : Finset ι) (f : ι → ℕ) {S : ℕ} (hS : ∑ i ∈ s, f i = S) :
    log (Nat.multinomial s f) + ∑ i ∈ s, (f i : ℝ) * log (f i) ≤ S * log S ∧
      S * log S ≤ log ((#s).multichoose S) + log (Nat.multinomial s f) +
        ∑ i ∈ s, (f i : ℝ) * log (f i) := by
  have h1 := Nat.multinomial_mul_prod_pow_le s f
  have h2 := Nat.pow_le_multichoose_mul_multinomial s f
  rw [hS] at h1 h2
  have hM : (0 : ℝ) < Nat.multinomial s f := by exact_mod_cast Nat.multinomial_pos s f
  have hP : (0 : ℝ) < ∏ i ∈ s, ((f i : ℝ) ^ f i) :=
    prod_pos fun i _ => by exact_mod_cast Nat.pow_self_pos (n := f i)
  have hSS : (0 : ℝ) < (S : ℝ) ^ S := by exact_mod_cast Nat.pow_self_pos (n := S)
  have h1' : (Nat.multinomial s f : ℝ) * ∏ i ∈ s, ((f i : ℝ) ^ f i) ≤ (S : ℝ) ^ S := by
    exact_mod_cast h1
  have h2' : (S : ℝ) ^ S ≤ ((#s).multichoose S : ℝ) *
      ((Nat.multinomial s f : ℝ) * ∏ i ∈ s, ((f i : ℝ) ^ f i)) := by exact_mod_cast h2
  have hC : (0 : ℝ) < ((#s).multichoose S : ℝ) :=
    pos_of_mul_pos_left (hSS.trans_le h2') (mul_pos hM hP).le
  have l1 := log_le_log (mul_pos hM hP) h1'
  have l2 := log_le_log hSS h2'
  rw [log_mul hC.ne' (mul_pos hM hP).ne'] at l2
  rw [log_mul hM.ne' hP.ne', log_prod_pow_self, log_pow] at l1 l2
  constructor <;> linarith

end Real

namespace Finset

/-- The upper bound of the method of types: `ln (S!/∏ f_i!) ≤ S H(f/S)` with `S = ∑ f_i`. -/
theorem log_multinomial_le_mul_entropy (s : Finset ι) (f : ι → ℕ) :
    Real.log (Nat.multinomial s f) ≤
      (∑ i ∈ s, f i : ℕ) * ∑ i ∈ s, Real.negMulLog ((f i : ℝ) / (∑ j ∈ s, f j : ℕ)) := by
  rw [Real.mul_sum_negMulLog_div_eq s f rfl]
  linarith [(Real.log_multinomial_bounds s f rfl).1]

/-- The lower bound of the method of types: `S H(f/S) ≤ ln (S!/∏ f_i!) + ln ((#s, S))` with
`S = ∑ f_i`. -/
theorem mul_entropy_le_log_multinomial_add (s : Finset ι) (f : ι → ℕ) :
    (∑ i ∈ s, f i : ℕ) * ∑ i ∈ s, Real.negMulLog ((f i : ℝ) / (∑ j ∈ s, f j : ℕ)) ≤
      Real.log (Nat.multinomial s f) + Real.log ((#s).multichoose (∑ i ∈ s, f i)) := by
  rw [Real.mul_sum_negMulLog_div_eq s f rfl]
  linarith [(Real.log_multinomial_bounds s f rfl).2]

end Finset
