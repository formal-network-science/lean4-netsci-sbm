module

public import Sbm.Karrer2011.DegreeCorrected
public import Sbm.Common.Basic.MeasureTheory.Integral.Dirichlet
public import Mathlib.Probability.Distributions.Gamma
public import Sbm.Common.Basic.Probability.Gamma

/-! # Section V: the marginal likelihood with conjugate priors

The marginal likelihood of the degree-corrected blockmodel is explicit for conjugate priors: the
degree parameters of each group Dirichlet, on the simplex `∑_{g_i = r} θ_i = 1` of the
constraint (15), and the block parameters `ω_rs`, `r ≤ s`, gamma, all independent. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset

namespace Karrer2011

variable {n K : ℕ}

/-- The degree parameters of the vertices, from those of each group. -/
def thetaOfGroups (g : Fin n → Fin K) (φ : (r : Fin K) → {i // g i = r} → ℝ) : Fin n → ℝ :=
  fun i => φ (g i) ⟨i, rfl⟩

/-- The symmetric block parameters, from those of the pairs of groups `r ≤ s`. -/
def omegaOfPairs (w : {q : Fin K × Fin K // q.1 ≤ q.2} → ℝ) : Fin K → Fin K → ℝ :=
  fun r s => w ⟨(min r s, max r s), min_le_max⟩

/-- The prior on the degree parameters: for each group `r`, independently, the Dirichlet law of
parameters `α_i`, `g_i = r`, on the simplex of the group (`i₀ r` a vertex of group `r`, the base
point of the construction of the Dirichlet law). -/
noncomputable def thetaPrior (g : Fin n → Fin K) (i₀ : (r : Fin K) → {i // g i = r})
    (α : Fin n → ℝ) : Measure ((r : Fin K) → {i // g i = r} → ℝ) :=
  Measure.pi fun r => dirichletMeasure (i₀ r) fun i => α i

/-- The prior on the block parameters: independent gamma laws of shapes `a q` and rates `b q`. -/
noncomputable def omegaPrior (a b : {q : Fin K × Fin K // q.1 ≤ q.2} → ℝ) :
    Measure ({q : Fin K × Fin K // q.1 ≤ q.2} → ℝ) :=
  Measure.pi fun q => gammaMeasure (a q) (b q)

/-- The degree parameter of a vertex of group `r`, read from the parameters of group `r`. -/
theorem thetaOfGroups_coe (g : Fin n → Fin K) (φ : (r : Fin K) → {i // g i = r} → ℝ) (r : Fin K)
    (i : {i // g i = r}) : thetaOfGroups g φ i = φ r i := by
  obtain ⟨i, rfl⟩ := i; rfl

/-- The sum of the degree parameters of group `r`. -/
theorem sum_filter_thetaOfGroups (g : Fin n → Fin K) (φ : (r : Fin K) → {i // g i = r} → ℝ)
    (r : Fin K) : ∑ i with g i = r, thetaOfGroups g φ i = ∑ i : {i // g i = r}, φ r i := by
  rw [← Finset.sum_subtype_eq_sum_filter]
  simp only [Finset.subtype_univ]
  exact Finset.sum_congr rfl fun i _ => thetaOfGroups_coe g φ r i

/-- The block parameters built from the pairs `r ≤ s` are symmetric. -/
theorem omegaOfPairs_symm (w : {q : Fin K × Fin K // q.1 ≤ q.2} → ℝ) (r s : Fin K) :
    omegaOfPairs w r s = omegaOfPairs w s r := by
  simp [omegaOfPairs, min_comm, max_comm]

/-- `m_rs = m_sr` for a symmetric adjacency matrix. -/
private theorem blockEdges_symm_of_isAdj {A : Fin n → Fin n → ℕ} (hA : IsAdj A)
    (g : Fin n → Fin K) (r s : Fin K) : blockEdges A g r s = blockEdges A g s r := by
  unfold blockEdges
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [hA.1 j i]
  simp only [and_comm]

/-- The gamma law is carried by the nonnegative reals. -/
theorem ae_nonneg_gammaMeasure {a b : ℝ} : ∀ᵐ x ∂(gammaMeasure a b), 0 ≤ x := by
  rw [gammaMeasure, ae_withDensity_iff
    (by unfold gammaPDF; exact (measurable_gammaPDFReal a b).ennreal_ofReal)]
  refine ae_of_all _ fun x hx => ?_
  by_contra h
  exact hx (gammaPDF_of_neg (not_le.mp h))

/-- **Section V** (`karrer2011:conjugate-marginal`): the marginal likelihood of the
degree-corrected blockmodel with the conjugate priors, Dirichlet for `θ` within each group and gamma
for `ω`, is explicit:
`P(G | g) = ∏_r [Γ(∑_{g_i=r} α_i) / Γ(∑_{g_i=r} α_i + κ_r) ∏_{g_i=r} Γ(α_i + k_i) / Γ(α_i)]
  ⋅ ∏_{r ≤ s} b^a / Γ(a) ⋅ Γ(a + e) / (b + c)^{a + e} / ∏_{i<j} A_ij! ∏_i 2^{A_ii/2} (A_ii/2)!`,
with `e = m_rs`, `c = 1` for `r < s` and `e = m_rr / 2`, `c = 1/2` for `r = s`. -/
theorem conclusions_conjugateMarginal {A : Fin n → Fin n → ℕ} (hA : IsAdj A) (g : Fin n → Fin K)
    (i₀ : (r : Fin K) → {i // g i = r}) {α : Fin n → ℝ} (hα : ∀ i, 0 < α i)
    {a b : {q : Fin K × Fin K // q.1 ≤ q.2} → ℝ} (ha : ∀ q, 0 < a q) (hb : ∀ q, 0 < b q) :
    ∫ w, ∫ φ, likelihoodDC A (thetaOfGroups g φ) (omegaOfPairs w) g ∂(thetaPrior g i₀ α)
        ∂(omegaPrior a b) =
      (normalizer A : ℝ)⁻¹ *
        (∏ r, Real.Gamma (∑ i : {i // g i = r}, α i) /
            Real.Gamma (∑ i : {i // g i = r}, α i + groupDegree A g r) *
          ∏ i : {i // g i = r}, Real.Gamma (α i + degree A i) / Real.Gamma (α i)) *
        ∏ q, b q ^ a q / Real.Gamma (a q) *
          (Real.Gamma (a q + (if q.1.1 = q.1.2 then (blockEdges A g q.1.1 q.1.1 : ℝ) / 2
              else blockEdges A g q.1.1 q.1.2)) /
            (b q + (if q.1.1 = q.1.2 then 1 / 2 else 1)) ^
              (a q + (if q.1.1 = q.1.2 then (blockEdges A g q.1.1 q.1.1 : ℝ) / 2
                else blockEdges A g q.1.1 q.1.2))) := by
  classical
  have : ∀ r, IsProbabilityMeasure (dirichletMeasure (i₀ r) fun i : {i // g i = r} => α i) :=
    fun r => isProbabilityMeasure_dirichletMeasure _ _ fun i => hα i
  have : ∀ q, IsProbabilityMeasure (gammaMeasure (a q) (b q)) :=
    fun q => isProbabilityMeasure_gammaMeasure (ha q) (hb q)
  set W : ({q : Fin K × Fin K // q.1 ≤ q.2} → ℝ) → ℝ := fun w =>
    ∏ r, ∏ s, omegaOfPairs w r s ^ ((blockEdges A g r s : ℝ) / 2) *
      Real.exp (-(1 / 2 * omegaOfPairs w r s)) with hW
  set D : ℝ := ∏ r, Real.Gamma (∑ i : {i // g i = r}, α i) /
      Real.Gamma (∑ i : {i // g i = r}, α i + groupDegree A g r) *
    ∏ i : {i // g i = r}, Real.Gamma (α i + degree A i) / Real.Gamma (α i) with hD
  -- The Dirichlet moments of the degree parameters.
  have hmoment : ∫ φ, ∏ i, thetaOfGroups g φ i ^ degree A i ∂(thetaPrior g i₀ α) = D := by
    have : ∀ φ : (r : Fin K) → {i // g i = r} → ℝ, ∏ i, thetaOfGroups g φ i ^ degree A i =
        ∏ r, ∏ i : {i // g i = r}, φ r i ^ degree A i := by
      intro φ
      rw [← Fintype.prod_fiberwise g]
      exact Finset.prod_congr rfl fun r _ => Finset.prod_congr rfl fun i _ => by
        rw [thetaOfGroups_coe]
    simp_rw [this]
    rw [thetaPrior, integral_fintype_prod_eq_prod
      (f := fun r (ψ : {i // g i = r} → ℝ) => ∏ i : {i // g i = r}, ψ i ^ degree A i)]
    refine Finset.prod_congr rfl fun r _ => ?_
    rw [integral_prod_pow_dirichletMeasure (i₀ r) (fun i : {i // g i = r} => α i) (fun i => hα i)
      (fun i => degree A i)]
    congr 3
    rw [groupDegree, ← Finset.sum_subtype_eq_sum_filter]
    simp
  -- The inner integral, over the degree parameters.
  have hinner : ∀ w : {q : Fin K × Fin K // q.1 ≤ q.2} → ℝ, (∀ q, 0 ≤ w q) →
      ∫ φ, likelihoodDC A (thetaOfGroups g φ) (omegaOfPairs w) g ∂(thetaPrior g i₀ α) =
        (normalizer A : ℝ)⁻¹ * D * W w := by
    intro w hw
    have hae : ∀ᵐ φ ∂(thetaPrior g i₀ α), ∀ r, (∀ i, 0 ≤ φ r i) ∧ ∑ i, φ r i = 1 := by
      unfold thetaPrior
      rw [ae_all_iff]
      intro r
      exact (measurePreserving_eval (fun r => dirichletMeasure (i₀ r)
        fun i : {i // g i = r} => α i) r).quasiMeasurePreserving.ae
        (ae_dirichletMeasure_mem_simplex (i₀ r) _)
    have hω : ∀ r s, 0 ≤ omegaOfPairs w r s := fun r s => hw _
    rw [integral_congr_ae (hae.mono fun φ hφ => equation16 hA
      (θ := thetaOfGroups g φ) (fun i => (hφ (g i)).1 ⟨i, rfl⟩) (omegaOfPairs_symm w) hω
      (fun r => (sum_filter_thetaOfGroups g φ r).trans (hφ r).2))]
    rw [integral_mul_const, integral_const_mul, hmoment]
  -- The block part as a product over the pairs of groups.
  set G : {q : Fin K × Fin K // q.1 ≤ q.2} → ℝ → ℝ := fun q x =>
    if q.1.1 = q.1.2 then x ^ ((blockEdges A g q.1.1 q.1.2 : ℝ) / 2) * Real.exp (-(1 / 2 * x))
    else (x ^ ((blockEdges A g q.1.1 q.1.2 : ℝ) / 2) * Real.exp (-(1 / 2 * x))) ^ 2 with hG
  have hWG : ∀ w, W w = ∏ q, G q (w q) := by
    intro w
    have hF : ∀ r s, omegaOfPairs w r s ^ ((blockEdges A g r s : ℝ) / 2) *
        Real.exp (-(1 / 2 * omegaOfPairs w r s)) = omegaOfPairs w s r ^
          ((blockEdges A g s r : ℝ) / 2) * Real.exp (-(1 / 2 * omegaOfPairs w s r)) := by
      intro r s
      rw [omegaOfPairs_symm, blockEdges_symm_of_isAdj hA g]
    rw [hW]
    dsimp only
    rw [prod_pairs_symm hF]
    have := prod_pairs_le (n := K) (fun r s => if r = s then
      omegaOfPairs w r s ^ ((blockEdges A g r s : ℝ) / 2) * Real.exp (-(1 / 2 * omegaOfPairs w r s))
      else (omegaOfPairs w r s ^ ((blockEdges A g r s : ℝ) / 2) *
        Real.exp (-(1 / 2 * omegaOfPairs w r s))) ^ 2)
    simp only at this
    rw [show (∏ q : {q : Fin K × Fin K // q.1 ≤ q.2}, G q (w q)) = _ from
      Finset.prod_congr rfl fun q _ => ?_, this]
    · rw [← Finset.prod_pow]
      congr 1
      · refine Finset.prod_congr rfl fun r _ => ?_
        rw [← Finset.prod_pow]
        exact Finset.prod_congr rfl fun s hs => by
          have hrs : r ≠ s := (Finset.mem_filter.mp hs).2.ne
          simp only [hrs, ite_false]
    · obtain ⟨⟨r, s⟩, hrs⟩ := q
      simp only [hG, omegaOfPairs, min_eq_left hrs, max_eq_right hrs]
  -- The gamma integrals.
  have hgamma : ∀ q, ∫ x, G q x ∂(gammaMeasure (a q) (b q)) =
      b q ^ a q / Real.Gamma (a q) *
        (Real.Gamma (a q + (if q.1.1 = q.1.2 then (blockEdges A g q.1.1 q.1.1 : ℝ) / 2
            else blockEdges A g q.1.1 q.1.2)) /
          (b q + (if q.1.1 = q.1.2 then 1 / 2 else 1)) ^
            (a q + (if q.1.1 = q.1.2 then (blockEdges A g q.1.1 q.1.1 : ℝ) / 2
              else blockEdges A g q.1.1 q.1.2))) := by
    intro q
    by_cases hq : q.1.1 = q.1.2
    · simp only [hG, hq, ite_true]
      rw [← integral_rpow_mul_exp_neg_mul_gammaMeasure (ha q) (hb q) (by positivity)
        (by linarith [hb q])]
    · simp only [hG, hq, ite_false]
      rw [← integral_rpow_mul_exp_neg_mul_gammaMeasure (ha q) (hb q) (by positivity)
        (by linarith [hb q])]
      refine integral_congr_ae (ae_nonneg_gammaMeasure.mono fun x hx => ?_)
      dsimp only
      rw [mul_pow, ← Real.rpow_natCast (x ^ _), ← Real.rpow_mul hx, ← Real.exp_natCast_mul]
      congr 2 <;> push_cast <;> ring
  -- The outer integral, over the block parameters.
  have hae_w : ∀ᵐ w ∂(omegaPrior a b), ∀ q, 0 ≤ w q := by
    unfold omegaPrior
    rw [ae_all_iff]
    intro q
    exact (measurePreserving_eval (fun q => gammaMeasure (a q) (b q)) q).quasiMeasurePreserving.ae
      ae_nonneg_gammaMeasure
  rw [integral_congr_ae (hae_w.mono fun w hw => hinner w hw), integral_const_mul]
  simp_rw [hWG]
  rw [omegaPrior, integral_fintype_prod_eq_prod (f := G)]
  simp_rw [hgamma]

end Karrer2011
