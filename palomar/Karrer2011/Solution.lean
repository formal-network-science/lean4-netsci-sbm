module

public import Sbm.Karrer2011.Defs
public import Sbm.Karrer2011.VertexMove
public import Sbm.Karrer2011.Results
public import Sbm.Karrer2011.Generation
public import Sbm.Karrer2011.Heuristic
public import Sbm.Karrer2011.Introduction
public import Sbm.Karrer2011.Conclusions
public import Sbm.Karrer2011.ConjugatePrior

/-! # Karrer, Newman 2011: the proofs of the statements of record

Restates each theorem of `Karrer2011.Challenge` word for word, in the namespace
`Karrer2011Challenge`,
and proves it from the library (formalize-math-paper, Phase 6). It is the entry point of the
library. -/

@[expose] public section

namespace Karrer2011Challenge

open MeasureTheory ProbabilityTheory Finset Karrer2011

/-- **Equation (1)**: under the standard blockmodel, the probability of `A` is `P(G | ω, g)`. -/
theorem equation1 {n K : ℕ} {A : Fin n → Fin n → ℕ} (hA : IsAdj A) {ω : Fin K → Fin K → ℝ}
    (hω : ∀ r s, 0 ≤ ω r s) (g : Fin n → Fin K) :
    (sbmNDC ω g).real {A} = likelihoodNDC A ω g :=
  Karrer2011.equation1 hA hω g

/-- **Equation (14)**: under the degree-corrected blockmodel, the probability of `A` is
`P(G | θ, ω, g)`. -/
theorem equation14 {n K : ℕ} {A : Fin n → Fin n → ℕ} (hA : IsAdj A) {θ : Fin n → ℝ}
    (hθ : ∀ i, 0 ≤ θ i) {ω : Fin K → Fin K → ℝ} (hω : ∀ r s, 0 ≤ ω r s) (g : Fin n → Fin K) :
    (sbmDC θ ω g).real {A} = likelihoodDC A θ ω g :=
  Karrer2011.equation14 hA hθ hω g

/-- The degree-corrected blockmodel is a probability law. -/
theorem isProbabilityMeasure_sbmDC {n K : ℕ} (θ : Fin n → ℝ) (ω : Fin K → Fin K → ℝ)
    (g : Fin n → Fin K) : IsProbabilityMeasure (sbmDC θ ω g) :=
  Karrer2011.isProbabilityMeasure_sbmDC θ ω g

/-- In the degree-corrected blockmodel, the mean of `A_ij` is `θ_i θ_j ω_{g_i g_j}`, the diagonal
included. -/
theorem sectionIII_meanAdj {n K : ℕ} {θ : Fin n → ℝ} (hθ : ∀ i, 0 ≤ θ i)
    {ω : Fin K → Fin K → ℝ} (hsym : ∀ r s, ω r s = ω s r) (hω : ∀ r s, 0 ≤ ω r s)
    (g : Fin n → Fin K) (i j : Fin n) :
    ∫ A, (A i j : ℝ) ∂(sbmDC θ ω g) = θ i * θ j * ω (g i) (g j) :=
  Karrer2011.sectionIII_meanAdj hθ hsym hω g i j

/-- **Equation (2)**: the likelihood of the standard blockmodel regrouped by blocks. -/
theorem equation2 {n K : ℕ} {A : Fin n → Fin n → ℕ} (hA : IsAdj A) {ω : Fin K → Fin K → ℝ}
    (hsym : ∀ r s, ω r s = ω s r) (hω : ∀ r s, 0 ≤ ω r s) (g : Fin n → Fin K) :
    likelihoodNDC A ω g =
      (normalizer A : ℝ)⁻¹ * ∏ r, ∏ s, ω r s ^ ((blockEdges A g r s : ℝ) / 2) *
        Real.exp (-(1 / 2 * ((groupSize g r : ℝ) * groupSize g s * ω r s))) :=
  Karrer2011.equation2 hA hsym hω g

/-- **Equation (5)**: `ω̂` maximizes the likelihood of the standard blockmodel. -/
theorem equation5 {n K : ℕ} {A : Fin n → Fin n → ℕ} (hA : IsAdj A) (g : Fin n → Fin K)
    {ω : Fin K → Fin K → ℝ} (hsym : ∀ r s, ω r s = ω s r) (hω : ∀ r s, 0 ≤ ω r s) :
    likelihoodNDC A ω g ≤ likelihoodNDC A (omegaHatNDC A g) g :=
  Karrer2011.equation5 hA g hsym hω

/-- The parameters `ω̂` of Eq. (5) are symmetric and nonnegative: a point of the parameter set
over which Eq. (5) maximizes. -/
theorem omegaHatNDC_symm_nonneg {n K : ℕ} {A : Fin n → Fin n → ℕ} (hA : IsAdj A)
    (g : Fin n → Fin K) :
    (∀ r s, omegaHatNDC A g r s = omegaHatNDC A g s r) ∧ ∀ r s, 0 ≤ omegaHatNDC A g r s :=
  Karrer2011.omegaHatNDC_symm_nonneg hA g

/-- **Equation (6)**: the logarithm of the maximized likelihood of the standard blockmodel. -/
theorem equation6 {n K : ℕ} {A : Fin n → Fin n → ℕ} (hA : IsAdj A) (g : Fin n → Fin K) :
    Real.log (likelihoodNDC A (omegaHatNDC A g) g) =
      objectiveNDC A g / 2 - numEdges A - Real.log (normalizer A) :=
  Karrer2011.equation6 hA g

/-- An assignment of largest objective (Eq. (6)), with its parameters `ω̂`, maximizes the
likelihood of the standard blockmodel over all assignments and parameters. -/
theorem sectionII_mostLikely {n K : ℕ} {A : Fin n → Fin n → ℕ} (hA : IsAdj A)
    {g : Fin n → Fin K} (hg : ∀ g' : Fin n → Fin K, objectiveNDC A g' ≤ objectiveNDC A g)
    (g' : Fin n → Fin K) {ω : Fin K → Fin K → ℝ} (hsym : ∀ r s, ω r s = ω s r)
    (hω : ∀ r s, 0 ≤ ω r s) :
    likelihoodNDC A ω g' ≤ likelihoodNDC A (omegaHatNDC A g) g :=
  Karrer2011.sectionII_mostLikely hA hg g' hsym hω

/-- **Equation (16)**: under the constraint (15), the likelihood of the degree-corrected
blockmodel regrouped by blocks. -/
theorem equation16 {n K : ℕ} {A : Fin n → Fin n → ℕ} (hA : IsAdj A) {θ : Fin n → ℝ}
    (hθ : ∀ i, 0 ≤ θ i) {ω : Fin K → Fin K → ℝ} (hsym : ∀ r s, ω r s = ω s r)
    (hω : ∀ r s, 0 ≤ ω r s) {g : Fin n → Fin K} (hsum : ∀ r, ∑ i with g i = r, θ i = 1) :
    likelihoodDC A θ ω g =
      (normalizer A : ℝ)⁻¹ * (∏ i, θ i ^ degree A i) *
        ∏ r, ∏ s, ω r s ^ ((blockEdges A g r s : ℝ) / 2) * Real.exp (-(1 / 2 * ω r s)) :=
  Karrer2011.equation16 hA hθ hsym hω hsum

/-- **Equation (18)**: `θ̂`, `ω̂` maximize the likelihood of the degree-corrected blockmodel under
the constraint (15), and `θ̂` satisfies (15) when every group has a positive total degree. -/
theorem equation18 {n K : ℕ} {A : Fin n → Fin n → ℕ} (hA : IsAdj A) (g : Fin n → Fin K) :
    ((∀ r, 0 < groupDegree A g r) → ∀ r, ∑ i with g i = r, thetaHat A g i = 1) ∧
      ∀ (θ : Fin n → ℝ) (ω : Fin K → Fin K → ℝ), (∀ i, 0 ≤ θ i) →
        (∀ r, ∑ i with g i = r, θ i = 1) → (∀ r s, ω r s = ω s r) → (∀ r s, 0 ≤ ω r s) →
        likelihoodDC A θ ω g ≤ likelihoodDC A (thetaHat A g) (omegaHatDC A g) g :=
  Karrer2011.equation18 hA g

/-- The parameters `ω̂` of Eq. (18) are symmetric and nonnegative. -/
theorem omegaHatDC_symm_nonneg {n K : ℕ} {A : Fin n → Fin n → ℕ} (hA : IsAdj A)
    (g : Fin n → Fin K) :
    (∀ r s, omegaHatDC A g r s = omegaHatDC A g s r) ∧ ∀ r s, 0 ≤ omegaHatDC A g r s :=
  Karrer2011.omegaHatDC_symm_nonneg hA g

/-- **Equation (19)**: at `θ̂`, `ω̂` the expected number of edge ends between groups `r` and `s`
is `m_rs`. -/
theorem equation19 {n K : ℕ} {A : Fin n → Fin n → ℕ} (hA : IsAdj A) (g : Fin n → Fin K)
    (r s : Fin K) :
    (∑ i, ∑ j, if g i = r ∧ g j = s then
        ∫ A', (A' i j : ℝ) ∂(sbmDC (thetaHat A g) (omegaHatDC A g) g) else 0) =
      blockEdges A g r s :=
  Karrer2011.equation19 hA g r s

/-- **Equation (20)**: at `θ̂`, `ω̂` the expected degree of each vertex is its degree. -/
theorem equation20 {n K : ℕ} {A : Fin n → Fin n → ℕ} (hA : IsAdj A) (g : Fin n → Fin K)
    (i : Fin n) :
    ∑ j, ∫ A', (A' i j : ℝ) ∂(sbmDC (thetaHat A g) (omegaHatDC A g) g) = degree A i :=
  Karrer2011.equation20 hA g i

/-- **Equation (23)**: the logarithm of the maximized likelihood of the degree-corrected
blockmodel. -/
theorem equation23 {n K : ℕ} {A : Fin n → Fin n → ℕ} (hA : IsAdj A) (g : Fin n → Fin K) :
    Real.log (likelihoodDC A (thetaHat A g) (omegaHatDC A g) g) =
      objectiveDC A g / 2 + (∑ i, (degree A i : ℝ) * Real.log (degree A i)) - numEdges A -
        Real.log (normalizer A) :=
  Karrer2011.equation23 hA g

/-- An assignment of largest objective (Eq. (23)) whose groups all have a positive total degree,
with its parameters `θ̂`, `ω̂`, is a point of the parameter set of the constraint (15) and maximizes
the likelihood of the degree-corrected blockmodel over all assignments and all parameters under
(15). -/
theorem sectionIII_mostLikely {n K : ℕ} {A : Fin n → Fin n → ℕ} (hA : IsAdj A)
    {g : Fin n → Fin K} (hκ : ∀ r, 0 < groupDegree A g r)
    (hg : ∀ g' : Fin n → Fin K, objectiveDC A g' ≤ objectiveDC A g)
    (g' : Fin n → Fin K) {θ : Fin n → ℝ} (hθ : ∀ i, 0 ≤ θ i)
    (hsum : ∀ r, ∑ i with g' i = r, θ i = 1) {ω : Fin K → Fin K → ℝ}
    (hsym : ∀ r s, ω r s = ω s r) (hω : ∀ r s, 0 ≤ ω r s) :
    (∀ r, ∑ i with g i = r, thetaHat A g i = 1) ∧
      likelihoodDC A θ ω g' ≤ likelihoodDC A (thetaHat A g) (omegaHatDC A g) g :=
  ⟨(Karrer2011.equation18 hA g).1 hκ,
    Karrer2011.sectionIII_mostLikely hA hg g' hθ hsum hsym hω⟩

/-- The form of Eq. (24) as a mutual information: the marginals of `p_K` are `κ_r / 2m`, and
`L(G | g) / 2m + log 2m` is the mutual information of `p_K`. -/
theorem sectionIII_mutualInfo {n K : ℕ} {A : Fin n → Fin n → ℕ} (hA : IsAdj A)
    (hm : 0 < numEdges A) (g : Fin n → Fin K) :
    (∀ r, ∑ t, edgeEndDist A g r t = groupDegree A g r / (2 * numEdges A)) ∧
      (∀ s, ∑ t, edgeEndDist A g t s = groupDegree A g s / (2 * numEdges A)) ∧
      mutualInfo (edgeEndDist A g) = objectiveDC A g / (2 * numEdges A) +
        Real.log (2 * numEdges A) :=
  Karrer2011.sectionIII_mutualInfo hA hm g

/-- **Equation (25)**, misprint corrected: the change of the objective of Eq. (23) when vertex `i`
moves from group `r = g i` to group `s ≠ r`. -/
theorem equation25 {n K : ℕ} {A : Fin n → Fin n → ℕ} (hA : IsAdj A) (g : Fin n → Fin K)
    (i : Fin n) {s : Fin K} (hs : s ≠ g i) :
    let r := g i
    let m := fun t t' => (blockEdges A g t t' : ℝ)
    let κ := fun t => (groupDegree A g t : ℝ)
    let k := fun t => (edgesToGroup A g i t : ℝ)
    let u := ((A i i / 2 : ℕ) : ℝ)
    objectiveDC A (Function.update g i s) - objectiveDC A g =
      (∑ t with t ≠ r ∧ t ≠ s,
          (aFn (m r t - k t) - aFn (m r t) + aFn (m s t + k t) - aFn (m s t))) +
        (aFn (m r s + k r - k s) - aFn (m r s)) +
        (bFn (m r r - 2 * (k r + u)) - bFn (m r r) + bFn (m s s + 2 * (k s + u)) - bFn (m s s)) -
        aFn (κ r - degree A i) + aFn (κ r) - aFn (κ s + degree A i) + aFn (κ s) :=
  Karrer2011.equation25 hA g i hs

end Karrer2011Challenge
