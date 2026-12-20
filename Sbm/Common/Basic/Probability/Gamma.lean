module

public import Mathlib.Probability.Distributions.Gamma

/-! # The support and a moment of the gamma law

The gamma law is carried by the nonnegative reals; for the gamma law of shape `a` and rate `b`, the
integral of `x^e exp(-c x)`. -/

@[expose] public section

open MeasureTheory Real Set

namespace ProbabilityTheory

/-- The moments of the gamma law against an exponential: for the gamma law of shape `a` and rate
`b`, `∫ x^e exp(-c x) = b^a / Γ(a) ⋅ Γ(a + e) / (b + c)^(a + e)`. -/
theorem integral_rpow_mul_exp_neg_mul_gammaMeasure {a b e c : ℝ} (ha : 0 < a) (hb : 0 < b)
    (he : 0 ≤ e) (hbc : 0 < b + c) :
    ∫ x, x ^ e * exp (-(c * x)) ∂(gammaMeasure a b) =
      b ^ a / Gamma a * (Gamma (a + e) / (b + c) ^ (a + e)) := by
  have hmeas : Measurable (gammaPDF a b) := by
    unfold gammaPDF; exact (measurable_gammaPDFReal a b).ennreal_ofReal
  rw [gammaMeasure, integral_withDensity_eq_integral_toReal_smul hmeas
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  have hne : ∀ᵐ x : ℝ, x ≠ 0 := by
    rw [ae_iff]; simp
  have h1 : (fun x => (gammaPDF a b x).toReal • (x ^ e * exp (-(c * x)))) =ᵐ[volume]
      Set.indicator (Ioi 0) (fun x => b ^ a / Gamma a * (x ^ (a + e - 1) * exp (-((b + c) * x)))) := by
    filter_upwards [hne] with x hx0
    rcases lt_or_gt_of_ne hx0 with hx | hx
    · rw [Set.indicator_of_notMem (by simpa using hx.le), gammaPDF_of_neg hx]
      simp
    · rw [Set.indicator_of_mem (mem_Ioi.mpr hx)]
      rw [gammaPDF, ENNReal.toReal_ofReal (gammaPDFReal_nonneg ha hb x), gammaPDFReal,
        smul_eq_mul]
      simp only [hx.le, ↓reduceIte]
      have : x ^ (a - 1) * x ^ e = x ^ (a + e - 1) := by
        rw [← rpow_add hx]; ring_nf
      rw [← this, show -((b + c) * x) = -(b * x) + -(c * x) by ring, exp_add]
      ring
  rw [integral_congr_ae h1, integral_indicator measurableSet_Ioi, integral_const_mul,
    integral_rpow_mul_exp_neg_mul_Ioi (by linarith) hbc, div_rpow zero_le_one hbc.le, one_rpow]
  ring

/-- The gamma law is carried by the nonnegative reals. -/
theorem ae_nonneg_gammaMeasure {a b : ℝ} : ∀ᵐ x ∂(gammaMeasure a b), 0 ≤ x := by
  rw [gammaMeasure, ae_withDensity_iff
    (by unfold gammaPDF; exact (measurable_gammaPDFReal a b).ennreal_ofReal)]
  refine ae_of_all _ fun x hx => ?_
  by_contra h
  exact hx (gammaPDF_of_neg (not_le.mp h))

end ProbabilityTheory
