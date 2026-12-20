module

public import Sbm.Karrer2011.StandardSBM

/-! # Section III: the degree-corrected stochastic blockmodel

The scale of the degree parameters, the constraint of Eq. (15) and its meaning, the likelihood
regrouped by blocks (Eq. (16)), its logarithm (Eq. (17)), its maximum (Eq. (18)), the expected
block edge counts and degrees at the maximum (Eqs. (19), (20)), the value of the maximum
(Eqs. (21), (22)), the objective `L(G | g)` of Eq. (23) as the profile log-likelihood, and its form
as a mutual information (Eq. (24)). -/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset

namespace Karrer2011

variable {n K : ℕ}

/-- **Section III** (`karrer2011:theta-scale`): the degree parameters are defined up to a factor
for each group, which the block parameters absorb: scaling `θ_i` by `c_{g_i} ≠ 0` and `ω_rs` by
`1 / (c_r c_s)` changes neither the model nor the likelihood. -/
theorem sectionIII_thetaScale (θ : Fin n → ℝ) (ω : Fin K → Fin K → ℝ) (g : Fin n → Fin K)
    {c : Fin K → ℝ} (hc : ∀ r, c r ≠ 0) :
    sbmDC (fun i => c (g i) * θ i) (fun r s => ω r s / (c r * c s)) g = sbmDC θ ω g ∧
      ∀ A, likelihoodDC A (fun i => c (g i) * θ i) (fun r s => ω r s / (c r * c s)) g =
        likelihoodDC A θ ω g := by
  sorry

/-- **Equation (15)** (`karrer2011:eq:sumrule`): under the constraint `∑_i θ_i δ_{g_i,r} = 1`,
`θ_i` is the probability that an edge end in the group of `i` lands on `i`: the expected degree of
`i` is `θ_i` times the expected total degree `κ_{g_i}` of its group. -/
theorem equation15 {θ : Fin n → ℝ} (hθ : ∀ i, 0 ≤ θ i) {ω : Fin K → Fin K → ℝ}
    (hsym : ∀ r s, ω r s = ω s r) (hω : ∀ r s, 0 ≤ ω r s) {g : Fin n → Fin K}
    (hsum : ∀ r, ∑ i with g i = r, θ i = 1) (i : Fin n) :
    ∑ j, ∫ A, (A i j : ℝ) ∂(sbmDC θ ω g) =
      θ i * ∑ i' with g i' = g i, ∑ j, ∫ A, (A i' j : ℝ) ∂(sbmDC θ ω g) := by
  sorry

/-- **Equation (16)** (`karrer2011:eq:dclikely1`): under the constraint (15), the likelihood of
Eq. (14) regrouped by blocks. -/
theorem equation16 {A : Fin n → Fin n → ℕ} (hA : IsAdj A) {θ : Fin n → ℝ} (hθ : ∀ i, 0 ≤ θ i)
    {ω : Fin K → Fin K → ℝ} (hsym : ∀ r s, ω r s = ω s r) (hω : ∀ r s, 0 ≤ ω r s)
    {g : Fin n → Fin K} (hsum : ∀ r, ∑ i with g i = r, θ i = 1) :
    likelihoodDC A θ ω g =
      (normalizer A : ℝ)⁻¹ * (∏ i, θ i ^ degree A i) *
        ∏ r, ∏ s, ω r s ^ ((blockEdges A g r s : ℝ) / 2) * Real.exp (-(1 / 2 * ω r s)) := by
  sorry

/-- **Equation (17)** (`karrer2011:eq:dcloglikely1`): the logarithm of the likelihood under the
constraint (15), up to a term that depends on the multigraph alone. As for Eq. (4), the identity
holds for `2 log P(G | θ, ω, g)`, which the paper writes `log P(G | θ, ω, g)`. Stated for
nonnegative `θ` and `ω` that are positive wherever `k_i > 0` and `m_rs > 0`, which contains the
paper's positive parameters and the maximum-likelihood parameters of Eq. (18). -/
theorem equation17 {A : Fin n → Fin n → ℕ} (hA : IsAdj A) {θ : Fin n → ℝ} (hθ : ∀ i, 0 ≤ θ i)
    {ω : Fin K → Fin K → ℝ} (hsym : ∀ r s, ω r s = ω s r) (hω : ∀ r s, 0 ≤ ω r s)
    {g : Fin n → Fin K} (hsum : ∀ r, ∑ i with g i = r, θ i = 1)
    (hθpos : ∀ i, 0 < degree A i → 0 < θ i)
    (hωpos : ∀ r s, 0 < blockEdges A g r s → 0 < ω r s) :
    2 * Real.log (likelihoodDC A θ ω g) =
      2 * (∑ i, (degree A i : ℝ) * Real.log (θ i)) +
        (∑ r, ∑ s, ((blockEdges A g r s : ℝ) * Real.log (ω r s) - ω r s)) -
        2 * Real.log (normalizer A) := by
  sorry

/-- **Equation (18)** (`karrer2011:eq:mlsoln`): `θ̂_i = k_i / κ_{g_i}` with `ω̂_rs = m_rs`
maximizes the likelihood over the nonnegative `θ` that satisfy the constraint (15) and the
symmetric nonnegative `ω`; when every group has a positive total degree, where `θ̂` is defined,
`θ̂` satisfies (15) itself. (The constraint (15) holds for no `θ` when a group is empty.) -/
theorem equation18 {A : Fin n → Fin n → ℕ} (hA : IsAdj A) (g : Fin n → Fin K) :
    ((∀ r, 0 < groupDegree A g r) → ∀ r, ∑ i with g i = r, thetaHat A g i = 1) ∧
      ∀ (θ : Fin n → ℝ) (ω : Fin K → Fin K → ℝ), (∀ i, 0 ≤ θ i) →
        (∀ r, ∑ i with g i = r, θ i = 1) → (∀ r s, ω r s = ω s r) → (∀ r s, 0 ≤ ω r s) →
        likelihoodDC A θ ω g ≤ likelihoodDC A (thetaHat A g) (omegaHatDC A g) g := by
  sorry

/-- **Equation (19)** (`karrer2011:eq:19`): the maximum-likelihood parameters preserve the expected
numbers of edges between groups: `∑_ij ⟨A_ij⟩ δ_{g_i,r} δ_{g_j,s} = m_rs`. -/
theorem equation19 {A : Fin n → Fin n → ℕ} (hA : IsAdj A) (g : Fin n → Fin K) (r s : Fin K) :
    (∑ i, ∑ j, if g i = r ∧ g j = s then
        ∫ A', (A' i j : ℝ) ∂(sbmDC (thetaHat A g) (omegaHatDC A g) g) else 0) =
      blockEdges A g r s := by
  sorry

/-- **Equation (20)** (`karrer2011:eq:20`): the maximum-likelihood parameters preserve the expected
degrees: `∑_j ⟨A_ij⟩ = k_i`. -/
theorem equation20 {A : Fin n → Fin n → ℕ} (hA : IsAdj A) (g : Fin n → Fin K) (i : Fin n) :
    ∑ j, ∫ A', (A' i j : ℝ) ∂(sbmDC (thetaHat A g) (omegaHatDC A g) g) = degree A i := by
  sorry

/-- **Section III** (`karrer2011:ndc-degree`): the standard blockmodel at its maximum-likelihood
parameters preserves the expected numbers of edges between groups, but gives every vertex of
group `r` the expected degree `κ_r / n_r`, ... -/
theorem sectionIII_ndcDegree {A : Fin n → Fin n → ℕ} (hA : IsAdj A) (g : Fin n → Fin K) :
    (∀ r s, (∑ i, ∑ j, if g i = r ∧ g j = s then
        ∫ A', (A' i j : ℝ) ∂(sbmNDC (omegaHatNDC A g) g) else 0) = blockEdges A g r s) ∧
      ∀ i, ∑ j, ∫ A', (A' i j : ℝ) ∂(sbmNDC (omegaHatNDC A g) g) =
        (groupDegree A g (g i) : ℝ) / groupSize g (g i) := by
  sorry

/-- **Section III** (`karrer2011:ndc-degree-ne`): ... which need not be the degree: a path on three
vertices in one group. -/
theorem sectionIII_ndcDegree_ne :
    ∃ (A : Fin 3 → Fin 3 → ℕ) (g : Fin 3 → Fin 1) (i : Fin 3), IsAdj A ∧
      ∑ j, ∫ A', (A' i j : ℝ) ∂(sbmNDC (omegaHatNDC A g) g) ≠ degree A i := by
  sorry

/-- **Equation (21)** (`karrer2011:eq:logpg`): the maximum of the logarithm of the likelihood, at
the parameters of Eq. (18), in the form of Eq. (17) (twice the logarithm, plus the term
`2 log ∏_{i<j} A_ij! ∏_i 2^{A_ii/2} (A_ii/2)!` of the multigraph alone). -/
theorem equation21 {A : Fin n → Fin n → ℕ} (hA : IsAdj A) (g : Fin n → Fin K) :
    2 * Real.log (likelihoodDC A (thetaHat A g) (omegaHatDC A g) g) +
        2 * Real.log (normalizer A) =
      2 * (∑ i, (degree A i : ℝ) * Real.log (degree A i / groupDegree A g (g i))) +
        (∑ r, ∑ s, (blockEdges A g r s : ℝ) * Real.log (blockEdges A g r s)) -
        2 * numEdges A := by
  sorry

/-- **Equation (22)** (`karrer2011:eq:22`):
`2 ∑_i k_i log (k_i / κ_{g_i}) = 2 ∑_i k_i log k_i - ∑_rs m_rs log κ_r κ_s`. -/
theorem equation22 {A : Fin n → Fin n → ℕ} (hA : IsAdj A) (g : Fin n → Fin K) :
    2 * (∑ i, (degree A i : ℝ) * Real.log (degree A i / groupDegree A g (g i))) =
      2 * (∑ i, (degree A i : ℝ) * Real.log (degree A i)) -
        ∑ r, ∑ s, (blockEdges A g r s : ℝ) *
          Real.log ((groupDegree A g r : ℝ) * groupDegree A g s) := by
  sorry

/-- **Equation (23)** (`karrer2011:eq:loglikely2`): the maximum of the log-likelihood of the
degree-corrected blockmodel, at `θ̂` and `ω̂`, is `L(G | g) / 2`, up to a term that depends on
the multigraph alone. -/
theorem equation23 {A : Fin n → Fin n → ℕ} (hA : IsAdj A) (g : Fin n → Fin K) :
    Real.log (likelihoodDC A (thetaHat A g) (omegaHatDC A g) g) =
      objectiveDC A g / 2 + (∑ i, (degree A i : ℝ) * Real.log (degree A i)) - numEdges A -
        Real.log (normalizer A) := by
  sorry

/-- **Section III** (`karrer2011:profile-dc`): the maximum of `L(G | g)` of Eq. (23) over the group
assignments gives the most likely assignment of the degree-corrected blockmodel: an assignment `g`
of largest objective whose groups all have a positive total degree (where `θ̂` is defined), with
its parameters `θ̂` and `ω̂`, maximizes the likelihood over all assignments and all parameters
under the constraint (15). -/
theorem sectionIII_mostLikely {A : Fin n → Fin n → ℕ} (hA : IsAdj A) {g : Fin n → Fin K}
    (hκ : ∀ r, 0 < groupDegree A g r)
    (hg : ∀ g' : Fin n → Fin K, objectiveDC A g' ≤ objectiveDC A g)
    (g' : Fin n → Fin K) {θ : Fin n → ℝ} (hθ : ∀ i, 0 ≤ θ i)
    (hsum : ∀ r, ∑ i with g' i = r, θ i = 1) {ω : Fin K → Fin K → ℝ}
    (hsym : ∀ r s, ω r s = ω s r) (hω : ∀ r s, 0 ≤ ω r s) :
    likelihoodDC A θ ω g' ≤ likelihoodDC A (thetaHat A g) (omegaHatDC A g) g := by
  sorry

/-- `∑_rs m_rs log (m_rs / (w_r w_s))`, for group weights `w`. -/
noncomputable def blockObjective (A : Fin n → Fin n → ℕ) (g : Fin n → Fin K) (w : Fin K → ℝ) : ℝ :=
  ∑ r, ∑ s, (blockEdges A g r s : ℝ) * Real.log (blockEdges A g r s / (w r * w s))

/-- **Section III** (`karrer2011:n-to-kappa`): the two objectives differ only by the weights of the
groups, the number of vertices `n_r` in Eq. (6) and the number of stubs `κ_r` in Eq. (23). -/
theorem sectionIII_nToKappa (A : Fin n → Fin n → ℕ) (g : Fin n → Fin K) :
    objectiveNDC A g = blockObjective A g (fun r => groupSize g r) ∧
      objectiveDC A g = blockObjective A g (fun r => groupDegree A g r) := by
  sorry

/-- **Equation (24)** (`karrer2011:eq:24`): `L(G | g)` of Eq. (23) up to a positive factor and an
additive constant, as the Kullback–Leibler divergence of `p_K` from `p_degree`. -/
theorem equation24 {A : Fin n → Fin n → ℕ} (hA : IsAdj A) (hm : 0 < numEdges A)
    (g : Fin n → Fin K) :
    klDivergence (edgeEndDist A g)
        (fun r s => (groupDegree A g r : ℝ) / (2 * numEdges A) *
          (groupDegree A g s / (2 * numEdges A))) =
      objectiveDC A g / (2 * numEdges A) + Real.log (2 * numEdges A) := by
  sorry

/-- The total variation distance `½ ∑_rs |p(r,s) - q(r,s)|`. -/
noncomputable def tvDistance (p q : Fin K → Fin K → ℝ) : ℝ :=
  1 / 2 * ∑ r, ∑ s, |p r s - q r s|

/-- The `f`-divergence `∑_rs q(r,s) f(p(r,s) / q(r,s))`. -/
noncomputable def fDivergence (f : ℝ → ℝ) (p q : Fin K → Fin K → ℝ) : ℝ :=
  ∑ r, ∑ s, q r s * f (p r s / q r s)

/-- **Section III** (`karrer2011:f-div`): the Kullback–Leibler divergence and the total variation
distance are both `f`-divergences, for `f(t) = t log t` and `f(t) = |t - 1| / 2`, for `q > 0`. -/
theorem sectionIII_fDivergence {p q : Fin K → Fin K → ℝ} (hq : ∀ r s, 0 < q r s) :
    klDivergence p q = fDivergence (fun t => t * Real.log t) p q ∧
      tvDistance p q = fDivergence (fun t => |t - 1| / 2) p q := by
  sorry

/-- **Section III** (`karrer2011:mutual-info`): `p_degree` is the product of the marginals of
`p_K`, so the divergence of Eq. (24) is the mutual information of the groups at the two ends of a
random edge. -/
theorem sectionIII_mutualInfo {A : Fin n → Fin n → ℕ} (hA : IsAdj A) (hm : 0 < numEdges A)
    (g : Fin n → Fin K) :
    (∀ r, ∑ t, edgeEndDist A g r t = groupDegree A g r / (2 * numEdges A)) ∧
      (∀ s, ∑ t, edgeEndDist A g t s = groupDegree A g s / (2 * numEdges A)) ∧
      mutualInfo (edgeEndDist A g) = objectiveDC A g / (2 * numEdges A) +
        Real.log (2 * numEdges A) := by
  sorry

end Karrer2011
