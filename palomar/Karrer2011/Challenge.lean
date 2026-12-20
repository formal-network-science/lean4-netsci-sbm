module

public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # Karrer, Newman 2011: the statements of record

Karrer, Newman, *Stochastic blockmodels and community structure in networks* (2011),
<https://doi.org/10.1103/PhysRevE.83.016107>.

The paper's main results, with `sorry` proofs, in Mathlib's vocabulary, in the namespace
`Karrer2011Challenge`
(formalize-math-paper, Phase 3). This module imports only Lean and Mathlib: Palomar accepts nothing
else in a Challenge but Tau Ceti and CSLib, which mark the entry as having qualified statement
dependencies.

## Conventions

The vertices are `Fin n`, the groups `Fin K`, a group assignment is `g : Fin n → Fin K`. A
multigraph with self-edges is its adjacency matrix `A : Fin n → Fin n → ℕ` (`IsAdj A`): symmetric,
`A i j` edges between `i ≠ j`, and `A i i` twice the number of self-edges at `i`. The degree
`k_i = ∑_j A i j` counts a self-edge twice; `n_r` is the size of group `r`,
`m_rs = ∑_ij A_ij [g_i = r][g_j = s]`, `κ_r = ∑_{g_i = r} k_i`, and `m` the number of edges.
Logarithms are natural, with `Real.log 0 = 0`, so that `x log x = 0` at `0`; division by zero is
zero, so the estimators `ω̂`, `θ̂` are `0` on an empty group or a group of total degree `0`; a
power `ω^{m/2}` is a real power with `0 ^ 0 = 1`. The models read a negative rate as `0`, and read
`ω` at `(g_i, g_j)` for `i < j`, the paper's model for a symmetric `ω`. The constraint (15),
`∑_{g_i = r} θ_i = 1` for every group `r`, holds for no `θ` when a group is empty.

## The statements

- The two blockmodels as laws of adjacency matrices (`sbmNDC`, `sbmDC`: independent Poisson
  numbers of edges between the pairs `i < j`, of mean `ω_{g_i g_j}` or `θ_i θ_j ω_{g_i g_j}`, and of
  self-edges at `i`, of half the mean): they are probability laws, the mean of `A i j` is
  `θ_i θ_j ω_{g_i g_j}`, and the probability of `A` is the likelihood of Eq. (1) or (14).
- Eq. (2) and Eq. (16): the likelihoods regrouped by blocks; Eq. (16) under the constraint
  `∑_{g_i = r} θ_i = 1` of Eq. (15).
- Eq. (5): `ω̂_rs = m_rs / (n_r n_s)` maximizes the standard likelihood over symmetric nonnegative
  `ω`; Eq. (6): the maximum's logarithm is `L(G | g) / 2` plus a term of the multigraph alone, so
  an assignment of largest objective `L` of Eq. (6), with `ω̂`, maximizes the likelihood over all
  assignments and parameters.
- Eq. (18): `θ̂_i = k_i / κ_{g_i}` and `ω̂_rs = m_rs` maximize the degree-corrected likelihood
  under (15), and `θ̂` satisfies (15) when every `κ_r > 0`, where it is defined; Eq. (23): the
  maximum's logarithm is `L(G | g) / 2` for the objective `L` of Eq. (23) plus a term of the
  multigraph alone, so an assignment of largest objective (with every `κ_r > 0`), with `θ̂` and
  `ω̂`, a point of the parameter set of (15), maximizes the likelihood over all assignments and
  all parameters under (15). The estimators `ω̂` are symmetric and nonnegative.
- Eqs. (19), (20): at `θ̂`, `ω̂` the expected `m_rs` and the expected degrees are those of `A`.
- Eq. (24): `L(G | g) / 2m + log 2m` is the mutual information of the groups at the two ends of a
  random edge, whose marginals are `κ_r / 2m`.
- Eq. (25): the change of the objective of Eq. (23) when one vertex moves, with the paper's
  misprint corrected (`a(m_rt - k_it)` where the paper prints `a(m_rt + k_it)`).

The identities of Eqs. (4) and (17), the paper's "log P", hold for `2 log P`; the statements here
concern the likelihood itself. -/

@[expose] public section

-- BEGIN SHARED DEFINITIONS

namespace Karrer2011

open MeasureTheory ProbabilityTheory Finset

/-- The adjacency matrix of an undirected multigraph with self-edges (Section II): `A` is
symmetric and each diagonal entry `A i i`, twice the number of self-edges at `i`, is even. -/
def IsAdj {n : ℕ} (A : Fin n → Fin n → ℕ) : Prop :=
  (∀ i j, A i j = A j i) ∧ ∀ i, Even (A i i)

/-- `n_r`, the number of vertices in group `r`. -/
def groupSize {n K : ℕ} (g : Fin n → Fin K) (r : Fin K) : ℕ :=
  #{i | g i = r}

/-- `m_rs = ∑_ij A_ij δ_{g_i,r} δ_{g_j,s}`, Eq. (3) (`karrer2011:eq:defsmrs`): the number of edges
between groups `r` and `s`, or twice that number if `r = s`. -/
def blockEdges {n K : ℕ} (A : Fin n → Fin n → ℕ) (g : Fin n → Fin K) (r s : Fin K) : ℕ :=
  ∑ i, ∑ j, if g i = r ∧ g j = s then A i j else 0

/-- `k_i = ∑_j A_ij`, the degree of vertex `i`; a self-edge counts twice. -/
def degree {n : ℕ} (A : Fin n → Fin n → ℕ) (i : Fin n) : ℕ :=
  ∑ j, A i j

/-- `κ_r = ∑_i k_i δ_{g_i,r}`, the sum of the degrees of the vertices of group `r`
(Eq. (12), `karrer2011:eq:defskappa`). -/
def groupDegree {n K : ℕ} (A : Fin n → Fin n → ℕ) (g : Fin n → Fin K) (r : Fin K) : ℕ :=
  ∑ i with g i = r, degree A i

/-- `m`, the number of edges of the multigraph: `A i j` edges between each pair `i < j`, and
`A i i / 2` self-edges at each `i`. -/
def numEdges {n : ℕ} (A : Fin n → Fin n → ℕ) : ℕ :=
  (∑ i, ∑ j with i < j, A i j) + ∑ i, A i i / 2

/-- The factor `∏_{i<j} A_ij! ∏_i 2^{A_ii/2} (A_ii/2)!` in the denominators of Eqs. (2) and (16),
which depends on the multigraph alone. -/
def normalizer {n : ℕ} (A : Fin n → Fin n → ℕ) : ℕ :=
  (∏ i, ∏ j with i < j, (A i j).factorial) * ∏ i, 2 ^ (A i i / 2) * (A i i / 2).factorial

/-- `P(G | ω, g)`, the likelihood of the standard (non-degree-corrected) stochastic blockmodel,
Eq. (1) (`karrer2011:eq:likely1`): independent Poisson numbers of edges, of mean `ω_{g_i g_j}`
between `i < j` and `ω_{g_i g_i} / 2` of self-edges at `i`. -/
noncomputable def likelihoodNDC {n K : ℕ} (A : Fin n → Fin n → ℕ) (ω : Fin K → Fin K → ℝ)
    (g : Fin n → Fin K) : ℝ :=
  (∏ i, ∏ j with i < j,
      ω (g i) (g j) ^ A i j / (A i j).factorial * Real.exp (-ω (g i) (g j))) *
    ∏ i, (ω (g i) (g i) / 2) ^ (A i i / 2) / (A i i / 2).factorial *
      Real.exp (-(ω (g i) (g i) / 2))

/-- `P(G | θ, ω, g)`, the likelihood of the degree-corrected stochastic blockmodel, Eq. (14)
(`karrer2011:eq:14`): independent Poisson numbers of edges, of mean `θ_i θ_j ω_{g_i g_j}` between
`i < j` and `θ_i² ω_{g_i g_i} / 2` of self-edges at `i`. -/
noncomputable def likelihoodDC {n K : ℕ} (A : Fin n → Fin n → ℕ) (θ : Fin n → ℝ)
    (ω : Fin K → Fin K → ℝ) (g : Fin n → Fin K) : ℝ :=
  (∏ i, ∏ j with i < j,
      (θ i * θ j * ω (g i) (g j)) ^ A i j / (A i j).factorial *
        Real.exp (-(θ i * θ j * ω (g i) (g j)))) *
    ∏ i, (θ i ^ 2 * ω (g i) (g i) / 2) ^ (A i i / 2) / (A i i / 2).factorial *
      Real.exp (-(θ i ^ 2 * ω (g i) (g i) / 2))

/-- `L(G | g) = ∑_rs m_rs log (m_rs / (n_r n_s))`, the unnormalized log-likelihood of the standard
stochastic blockmodel, Eq. (6) (`karrer2011:eq:loglikely1`): the objective function of the group
assignment. -/
noncomputable def objectiveNDC {n K : ℕ} (A : Fin n → Fin n → ℕ) (g : Fin n → Fin K) : ℝ :=
  ∑ r, ∑ s, (blockEdges A g r s : ℝ) *
    Real.log (blockEdges A g r s / ((groupSize g r : ℝ) * groupSize g s))

/-- `L(G | g) = ∑_rs m_rs log (m_rs / (κ_r κ_s))`, the unnormalized log-likelihood of the
degree-corrected stochastic blockmodel, Eq. (23) (`karrer2011:eq:loglikely2`): the objective
function of the group assignment. -/
noncomputable def objectiveDC {n K : ℕ} (A : Fin n → Fin n → ℕ) (g : Fin n → Fin K) : ℝ :=
  ∑ r, ∑ s, (blockEdges A g r s : ℝ) *
    Real.log (blockEdges A g r s / ((groupDegree A g r : ℝ) * groupDegree A g s))

/-- `ω̂_rs = m_rs / (n_r n_s)`, the maximum-likelihood parameters of the standard blockmodel,
Eq. (5) (`karrer2011:eq:5`). -/
noncomputable def omegaHatNDC {n K : ℕ} (A : Fin n → Fin n → ℕ) (g : Fin n → Fin K)
    (r s : Fin K) : ℝ :=
  blockEdges A g r s / ((groupSize g r : ℝ) * groupSize g s)

/-- `θ̂_i = k_i / κ_{g_i}`, the maximum-likelihood degree parameters, Eq. (18)
(`karrer2011:eq:mlsoln`). -/
noncomputable def thetaHat {n K : ℕ} (A : Fin n → Fin n → ℕ) (g : Fin n → Fin K) (i : Fin n) :
    ℝ :=
  degree A i / (groupDegree A g (g i) : ℝ)

/-- `ω̂_rs = m_rs`, the maximum-likelihood block parameters of the degree-corrected blockmodel,
Eq. (18) (`karrer2011:eq:mlsoln`). -/
noncomputable def omegaHatDC {n K : ℕ} (A : Fin n → Fin n → ℕ) (g : Fin n → Fin K)
    (r s : Fin K) : ℝ :=
  blockEdges A g r s

/-- The adjacency matrix of the multigraph with `c p` edges between the vertices `p.1 ≤ p.2` of
each pair `p` (self-edges when `p.1 = p.2`, counted twice on the diagonal). -/
def adjOfCounts {n : ℕ} (c : {p : Fin n × Fin n // p.1 ≤ p.2} → ℕ) : Fin n → Fin n → ℕ :=
  fun i j =>
    if h : i ≤ j then (if i = j then 2 * c ⟨(i, j), h⟩ else c ⟨(i, j), h⟩)
    else c ⟨(j, i), (not_le.mp h).le⟩

/-- The law of the adjacency matrix of a random multigraph in which the numbers of edges between
the vertices `i ≤ j` of each pair are independent Poisson variables of mean `rate i j` (of
self-edges when `i = j`). -/
noncomputable def poissonMultigraph {n : ℕ} (rate : Fin n → Fin n → ℝ) :
    Measure (Fin n → Fin n → ℕ) :=
  (Measure.pi fun p : {p : Fin n × Fin n // p.1 ≤ p.2} =>
    poissonMeasure (rate p.1.1 p.1.2).toNNReal).map adjOfCounts

/-- The standard stochastic blockmodel of Section II, as a law of adjacency matrices: the number of
edges between `i < j` is Poisson of mean `ω_{g_i g_j}`, the number of self-edges at `i` Poisson of
mean `ω_{g_i g_i} / 2`, all independent. -/
noncomputable def sbmNDC {n K : ℕ} (ω : Fin K → Fin K → ℝ) (g : Fin n → Fin K) :
    Measure (Fin n → Fin n → ℕ) :=
  poissonMultigraph fun i j => if i = j then ω (g i) (g i) / 2 else ω (g i) (g j)

/-- The degree-corrected stochastic blockmodel of Section III, as a law of adjacency matrices: the
number of edges between `i < j` is Poisson of mean `θ_i θ_j ω_{g_i g_j}`, the number of
self-edges at `i` Poisson of mean `θ_i² ω_{g_i g_i} / 2`, all independent. -/
noncomputable def sbmDC {n K : ℕ} (θ : Fin n → ℝ) (ω : Fin K → Fin K → ℝ) (g : Fin n → Fin K) :
    Measure (Fin n → Fin n → ℕ) :=
  poissonMultigraph fun i j =>
    if i = j then θ i ^ 2 * ω (g i) (g i) / 2 else θ i * θ j * ω (g i) (g j)

/-- `p_K(r, s) = m_rs / 2m`, the joint distribution of the groups `X`, `Y` at the two ends of an
edge chosen uniformly at random (Section II). -/
noncomputable def edgeEndDist {n K : ℕ} (A : Fin n → Fin n → ℕ) (g : Fin n → Fin K)
    (r s : Fin K) : ℝ :=
  blockEdges A g r s / (2 * numEdges A : ℝ)

/-- The mutual information `∑_rs p(r,s) log (p(r,s) / (p(r,·) p(·,s)))` of a joint distribution
`p` of two variables on `Fin K`, with `p(r,·) = ∑_t p(r,t)` and `p(·,s) = ∑_t p(t,s)` its marginals:
the Kullback–Leibler divergence of `p` from the product of its marginals. -/
noncomputable def mutualInfo {K : ℕ} (p : Fin K → Fin K → ℝ) : ℝ :=
  ∑ r, ∑ s, p r s * Real.log (p r s / ((∑ t, p r t) * ∑ t, p t s))

/-- `k_it`, the number of edges from `i` to the vertices of group `t` other than `i` itself
(Eq. (25)). -/
def edgesToGroup {n K : ℕ} (A : Fin n → Fin n → ℕ) (g : Fin n → Fin K) (i : Fin n) (t : Fin K) :
    ℕ :=
  ∑ j with j ≠ i ∧ g j = t, A i j

/-- `a(x) = 2 x log x`, with `a(0) = 0` (Eq. (25)). -/
noncomputable def aFn (x : ℝ) : ℝ :=
  2 * x * Real.log x

/-- `b(x) = x log x`, with `b(0) = 0` (Eq. (25)). -/
noncomputable def bFn (x : ℝ) : ℝ :=
  x * Real.log x

end Karrer2011

-- END SHARED DEFINITIONS

namespace Karrer2011Challenge

open MeasureTheory ProbabilityTheory Finset Karrer2011

/-- **Equation (1)**: under the standard blockmodel, the probability of `A` is `P(G | ω, g)`. -/
theorem equation1 {n K : ℕ} {A : Fin n → Fin n → ℕ} (hA : IsAdj A) {ω : Fin K → Fin K → ℝ}
    (hω : ∀ r s, 0 ≤ ω r s) (g : Fin n → Fin K) :
    (sbmNDC ω g).real {A} = likelihoodNDC A ω g := by
  sorry

/-- **Equation (14)**: under the degree-corrected blockmodel, the probability of `A` is
`P(G | θ, ω, g)`. -/
theorem equation14 {n K : ℕ} {A : Fin n → Fin n → ℕ} (hA : IsAdj A) {θ : Fin n → ℝ}
    (hθ : ∀ i, 0 ≤ θ i) {ω : Fin K → Fin K → ℝ} (hω : ∀ r s, 0 ≤ ω r s) (g : Fin n → Fin K) :
    (sbmDC θ ω g).real {A} = likelihoodDC A θ ω g := by
  sorry

/-- The degree-corrected blockmodel is a probability law. -/
theorem isProbabilityMeasure_sbmDC {n K : ℕ} (θ : Fin n → ℝ) (ω : Fin K → Fin K → ℝ)
    (g : Fin n → Fin K) : IsProbabilityMeasure (sbmDC θ ω g) := by
  sorry

/-- In the degree-corrected blockmodel, the mean of `A_ij` is `θ_i θ_j ω_{g_i g_j}`, the diagonal
included. -/
theorem sectionIII_meanAdj {n K : ℕ} {θ : Fin n → ℝ} (hθ : ∀ i, 0 ≤ θ i)
    {ω : Fin K → Fin K → ℝ} (hsym : ∀ r s, ω r s = ω s r) (hω : ∀ r s, 0 ≤ ω r s)
    (g : Fin n → Fin K) (i j : Fin n) :
    ∫ A, (A i j : ℝ) ∂(sbmDC θ ω g) = θ i * θ j * ω (g i) (g j) := by
  sorry

/-- **Equation (2)**: the likelihood of the standard blockmodel regrouped by blocks. -/
theorem equation2 {n K : ℕ} {A : Fin n → Fin n → ℕ} (hA : IsAdj A) {ω : Fin K → Fin K → ℝ}
    (hsym : ∀ r s, ω r s = ω s r) (hω : ∀ r s, 0 ≤ ω r s) (g : Fin n → Fin K) :
    likelihoodNDC A ω g =
      (normalizer A : ℝ)⁻¹ * ∏ r, ∏ s, ω r s ^ ((blockEdges A g r s : ℝ) / 2) *
        Real.exp (-(1 / 2 * ((groupSize g r : ℝ) * groupSize g s * ω r s))) := by
  sorry

/-- **Equation (5)**: `ω̂` maximizes the likelihood of the standard blockmodel. -/
theorem equation5 {n K : ℕ} {A : Fin n → Fin n → ℕ} (hA : IsAdj A) (g : Fin n → Fin K)
    {ω : Fin K → Fin K → ℝ} (hsym : ∀ r s, ω r s = ω s r) (hω : ∀ r s, 0 ≤ ω r s) :
    likelihoodNDC A ω g ≤ likelihoodNDC A (omegaHatNDC A g) g := by
  sorry

/-- The parameters `ω̂` of Eq. (5) are symmetric and nonnegative: a point of the parameter set
over which Eq. (5) maximizes. -/
theorem omegaHatNDC_symm_nonneg {n K : ℕ} {A : Fin n → Fin n → ℕ} (hA : IsAdj A)
    (g : Fin n → Fin K) :
    (∀ r s, omegaHatNDC A g r s = omegaHatNDC A g s r) ∧ ∀ r s, 0 ≤ omegaHatNDC A g r s := by
  sorry

/-- **Equation (6)**: the logarithm of the maximized likelihood of the standard blockmodel. -/
theorem equation6 {n K : ℕ} {A : Fin n → Fin n → ℕ} (hA : IsAdj A) (g : Fin n → Fin K) :
    Real.log (likelihoodNDC A (omegaHatNDC A g) g) =
      objectiveNDC A g / 2 - numEdges A - Real.log (normalizer A) := by
  sorry

/-- An assignment of largest objective (Eq. (6)), with its parameters `ω̂`, maximizes the
likelihood of the standard blockmodel over all assignments and parameters. -/
theorem sectionII_mostLikely {n K : ℕ} {A : Fin n → Fin n → ℕ} (hA : IsAdj A)
    {g : Fin n → Fin K} (hg : ∀ g' : Fin n → Fin K, objectiveNDC A g' ≤ objectiveNDC A g)
    (g' : Fin n → Fin K) {ω : Fin K → Fin K → ℝ} (hsym : ∀ r s, ω r s = ω s r)
    (hω : ∀ r s, 0 ≤ ω r s) :
    likelihoodNDC A ω g' ≤ likelihoodNDC A (omegaHatNDC A g) g := by
  sorry

/-- **Equation (16)**: under the constraint (15), the likelihood of the degree-corrected
blockmodel regrouped by blocks. -/
theorem equation16 {n K : ℕ} {A : Fin n → Fin n → ℕ} (hA : IsAdj A) {θ : Fin n → ℝ}
    (hθ : ∀ i, 0 ≤ θ i) {ω : Fin K → Fin K → ℝ} (hsym : ∀ r s, ω r s = ω s r)
    (hω : ∀ r s, 0 ≤ ω r s) {g : Fin n → Fin K} (hsum : ∀ r, ∑ i with g i = r, θ i = 1) :
    likelihoodDC A θ ω g =
      (normalizer A : ℝ)⁻¹ * (∏ i, θ i ^ degree A i) *
        ∏ r, ∏ s, ω r s ^ ((blockEdges A g r s : ℝ) / 2) * Real.exp (-(1 / 2 * ω r s)) := by
  sorry

/-- **Equation (18)**: `θ̂`, `ω̂` maximize the likelihood of the degree-corrected blockmodel under
the constraint (15), and `θ̂` satisfies (15) when every group has a positive total degree. -/
theorem equation18 {n K : ℕ} {A : Fin n → Fin n → ℕ} (hA : IsAdj A) (g : Fin n → Fin K) :
    ((∀ r, 0 < groupDegree A g r) → ∀ r, ∑ i with g i = r, thetaHat A g i = 1) ∧
      ∀ (θ : Fin n → ℝ) (ω : Fin K → Fin K → ℝ), (∀ i, 0 ≤ θ i) →
        (∀ r, ∑ i with g i = r, θ i = 1) → (∀ r s, ω r s = ω s r) → (∀ r s, 0 ≤ ω r s) →
        likelihoodDC A θ ω g ≤ likelihoodDC A (thetaHat A g) (omegaHatDC A g) g := by
  sorry

/-- The parameters `ω̂` of Eq. (18) are symmetric and nonnegative. -/
theorem omegaHatDC_symm_nonneg {n K : ℕ} {A : Fin n → Fin n → ℕ} (hA : IsAdj A)
    (g : Fin n → Fin K) :
    (∀ r s, omegaHatDC A g r s = omegaHatDC A g s r) ∧ ∀ r s, 0 ≤ omegaHatDC A g r s := by
  sorry

/-- **Equation (19)**: at `θ̂`, `ω̂` the expected number of edge ends between groups `r` and `s`
is `m_rs`. -/
theorem equation19 {n K : ℕ} {A : Fin n → Fin n → ℕ} (hA : IsAdj A) (g : Fin n → Fin K)
    (r s : Fin K) :
    (∑ i, ∑ j, if g i = r ∧ g j = s then
        ∫ A', (A' i j : ℝ) ∂(sbmDC (thetaHat A g) (omegaHatDC A g) g) else 0) =
      blockEdges A g r s := by
  sorry

/-- **Equation (20)**: at `θ̂`, `ω̂` the expected degree of each vertex is its degree. -/
theorem equation20 {n K : ℕ} {A : Fin n → Fin n → ℕ} (hA : IsAdj A) (g : Fin n → Fin K)
    (i : Fin n) :
    ∑ j, ∫ A', (A' i j : ℝ) ∂(sbmDC (thetaHat A g) (omegaHatDC A g) g) = degree A i := by
  sorry

/-- **Equation (23)**: the logarithm of the maximized likelihood of the degree-corrected
blockmodel. -/
theorem equation23 {n K : ℕ} {A : Fin n → Fin n → ℕ} (hA : IsAdj A) (g : Fin n → Fin K) :
    Real.log (likelihoodDC A (thetaHat A g) (omegaHatDC A g) g) =
      objectiveDC A g / 2 + (∑ i, (degree A i : ℝ) * Real.log (degree A i)) - numEdges A -
        Real.log (normalizer A) := by
  sorry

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
      likelihoodDC A θ ω g' ≤ likelihoodDC A (thetaHat A g) (omegaHatDC A g) g := by
  sorry

/-- The form of Eq. (24) as a mutual information: the marginals of `p_K` are `κ_r / 2m`, and
`L(G | g) / 2m + log 2m` is the mutual information of `p_K`. -/
theorem sectionIII_mutualInfo {n K : ℕ} {A : Fin n → Fin n → ℕ} (hA : IsAdj A)
    (hm : 0 < numEdges A) (g : Fin n → Fin K) :
    (∀ r, ∑ t, edgeEndDist A g r t = groupDegree A g r / (2 * numEdges A)) ∧
      (∀ s, ∑ t, edgeEndDist A g t s = groupDegree A g s / (2 * numEdges A)) ∧
      mutualInfo (edgeEndDist A g) = objectiveDC A g / (2 * numEdges A) +
        Real.log (2 * numEdges A) := by
  sorry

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
        aFn (κ r - degree A i) + aFn (κ r) - aFn (κ s + degree A i) + aFn (κ s) := by
  sorry

end Karrer2011Challenge
