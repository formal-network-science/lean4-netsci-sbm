module

public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.GiryMonad
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Algebra.MvPolynomial.Coeff

/-! # The splitting of a Poisson number of independent draws

If a Poisson number `N` of items, of rate `r`, are each given a type `t` independently with
probability `p t`, the numbers of items of the types are independent Poisson variables, of rates
`r * p t`. Here the types are a finite type `T`, the `N` independent draws the product measure on
`Fin N → T`, and their counts the map `Fin N → T` to `T → ℕ` that counts each type. -/

@[expose] public section

open MeasureTheory
open scoped NNReal

namespace ProbabilityTheory

variable {T : Type*} [Fintype T] [DecidableEq T]

/-- The number of times each value occurs in the word `f`. -/
def countVec {N : ℕ} (f : Fin N → T) (t : T) : ℕ :=
  (Finset.univ.filter fun m => f m = t).card

/-- A product over the letters of a word, grouped by letter. -/
theorem prod_comp_eq_prod_pow_countVec {M : Type*} [CommMonoid M] {N : ℕ} (f : Fin N → T)
    (x : T → M) : ∏ m, x (f m) = ∏ t, x t ^ countVec f t := by
  rw [← Finset.prod_fiberwise' Finset.univ f x]
  refine Finset.prod_congr rfl fun t _ => ?_
  rw [Finset.prod_const, countVec]

/-- The number of words of length `N` with `c t` letters `t` is the multinomial coefficient
`N! / ∏_t (c t)!` when `∑_t c t = N`, and zero otherwise. -/
theorem card_countVec_eq (N : ℕ) (c : T → ℕ) :
    (Finset.univ.filter fun f : Fin N → T => countVec f = c).card =
      if ∑ t, c t = N then Nat.multinomial Finset.univ c else 0 := by
  classical
  set d : T →₀ ℕ := Finsupp.equivFunOnFinite.symm c with hd
  have key := MvPolynomial.coeff_sum_X_pow_of_fintype (R := ℕ) d N
  have hexp : (∑ t, MvPolynomial.X t : MvPolynomial T ℕ) ^ N =
      ∑ f : Fin N → T, MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm (countVec f)) 1 := by
    rw [← Fin.prod_const, Finset.prod_univ_sum]
    simp only [Fintype.piFinset_univ]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [prod_comp_eq_prod_pow_countVec f MvPolynomial.X, MvPolynomial.monomial_eq, map_one, one_mul,
      Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
    simp
  rw [hexp, MvPolynomial.coeff_sum] at key
  simp only [MvPolynomial.coeff_monomial] at key
  rw [Finset.sum_boole] at key
  have hsum : d.sum (fun _ m => m) = ∑ t, c t := by
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]; simp [hd]
  have hmult : d.multinomial = Nat.multinomial Finset.univ c := by
    rw [Finsupp.multinomial_eq_of_support_subset (Finset.subset_univ _)]
    simp [hd]
  rw [hsum, hmult] at key
  simp only [Nat.cast_id] at key
  rw [← key]
  congr 1
  ext f
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, hd]
  exact (Finsupp.equivFunOnFinite.symm.injective.eq_iff).symm


variable [MeasurableSpace T] [MeasurableSingletonClass T]

/-- The law of the counts of `N` independent draws from `μ`: the multinomial distribution. -/
noncomputable def multinomialMeasure (N : ℕ) (μ : Measure T) : Measure (T → ℕ) :=
  (Measure.pi fun _ : Fin N => μ).map countVec

/-- The law of the counts of `N` independent draws from `μ` at a count vector `c` with
`∑ t, c t = N`: the multinomial probability `N! / ∏ c_t! ∏ μ{t}^{c_t}`. -/
theorem multinomialMeasure_real_singleton (N : ℕ) (μ : Measure T) [IsProbabilityMeasure μ]
    (c : T → ℕ) :
    (multinomialMeasure N μ).real {c} =
      if ∑ t, c t = N then
        (Nat.multinomial Finset.univ c : ℝ) * ∏ t, (μ.real {t}) ^ c t
      else 0 := by
  classical
  have hmeas : Measurable (countVec : (Fin N → T) → T → ℕ) := measurable_of_countable _
  rw [multinomialMeasure, map_measureReal_apply hmeas (measurableSet_singleton c)]
  have hpre : countVec ⁻¹' {c} =
      ((Finset.univ.filter fun f : Fin N → T => countVec f = c : Finset _) : Set (Fin N → T)) := by
    ext f; simp
  rw [hpre, ← sum_measureReal_singleton]
  have hterm : ∀ f ∈ Finset.univ.filter fun f : Fin N → T => countVec f = c,
      (Measure.pi fun _ : Fin N => μ).real {f} = ∏ t, (μ.real {t}) ^ c t := by
    intro f hf
    rw [Finset.mem_filter] at hf
    rw [measureReal_def, Measure.pi_singleton, ENNReal.toReal_prod]
    simp_rw [← measureReal_def]
    rw [prod_comp_eq_prod_pow_countVec f (fun t => μ.real {t}), hf.2]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, card_countVec_eq, nsmul_eq_mul]
  split_ifs <;> simp

instance (N : ℕ) (μ : Measure T) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (multinomialMeasure N μ) := by
  unfold multinomialMeasure; infer_instance

/-- **Poisson splitting.** A Poisson number of rate `r` of independent draws from the probability
measure `μ` on the finite type `T` has independent Poisson counts, of rates `r * μ{t}`. -/
theorem poissonMeasure_bind_multinomialMeasure (r : ℝ≥0) (μ : Measure T) [IsProbabilityMeasure μ] :
    (poissonMeasure r).bind (fun N => multinomialMeasure N μ) =
      Measure.pi fun t => poissonMeasure (r * (μ.real {t}).toNNReal) := by
  classical
  apply Measure.ext_of_singleton
  intro c
  set S := ∑ t, c t with hS
  have hF : Measurable (fun N : ℕ => multinomialMeasure N μ) := measurable_of_countable _
  rw [Measure.bind_apply (measurableSet_singleton c) hF.aemeasurable]
  rw [poissonMeasure, lintegral_sum_measure]
  simp_rw [lintegral_smul_measure, lintegral_dirac]
  have hmult : ∀ N, multinomialMeasure N μ {c} =
      ENNReal.ofReal (if S = N then
        (Nat.multinomial Finset.univ c : ℝ) * ∏ t, (μ.real {t}) ^ c t else 0) := by
    intro N
    rw [← multinomialMeasure_real_singleton, ofReal_measureReal]
  rw [tsum_eq_single S]
  · rw [Measure.pi_singleton, hmult S]
    simp only [↓reduceIte]
    rw [smul_eq_mul, ← ENNReal.ofReal_mul (by positivity)]
    simp_rw [poissonMeasure_singleton]
    rw [← ENNReal.ofReal_prod_of_nonneg (fun t _ => by positivity)]
    congr 1
    have hp : ∀ t, 0 ≤ μ.real {t} := fun t => measureReal_nonneg
    have hp1 : ∑ t, μ.real {t} = 1 := by
      rw [sum_measureReal_singleton, Finset.coe_univ, probReal_univ]
    simp only [NNReal.coe_mul, Real.coe_toNNReal _ (hp _)]
    simp_rw [mul_pow, div_eq_mul_inv]
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
      ← Real.exp_sum, Finset.prod_pow_eq_pow_sum, Finset.sum_neg_distrib, ← Finset.mul_sum, hp1,
      mul_one, ← hS]
    have hspec := Nat.multinomial_spec Finset.univ c
    rw [← hS] at hspec
    have hfac : (S.factorial : ℝ) = (∏ t, ((c t).factorial : ℝ)) * Nat.multinomial Finset.univ c := by
      exact_mod_cast hspec.symm
    rw [hfac, Finset.prod_inv_distrib]
    have hpos : (∏ t, ((c t).factorial : ℝ)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun t _ => by positivity
    have hmpos : (Nat.multinomial Finset.univ c : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.multinomial_pos _ _).ne'
    field_simp
  · intro N hN
    rw [hmult N]
    simp [Ne.symm hN]

end ProbabilityTheory
