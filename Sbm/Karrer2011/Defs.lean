module

public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # The definitions of the Challenge

The definitions that the Challenge states its theorems with, between the markers of
`scripts/sync_challenge_defs.py`, which copies them word for word into the Challenge,
`palomar/Karrer2011/Challenge.lean`
(formalize-math-paper, `references/palomar.md`, Section 2).

This module imports exactly what the Challenge imports: Lean, Mathlib, and nothing from this
project, from `NetworkScience` or from any other repository of the collection.

## Conventions

The vertices are `Fin n`, the groups `Fin K`, and a group assignment is `g : Fin n → Fin K`. A
multigraph with self-edges is given by its adjacency matrix `A : Fin n → Fin n → ℕ`, symmetric, with
`A i j` the number of edges between `i ≠ j` and `A i i` twice the number of self-edges at `i`
(Section II of the paper). Logarithms are natural, and `Real.log 0 = 0`, so that `x * Real.log x`
is `0` at `0`, the convention the paper states for the functions `a` and `b` of Eq. (25). Division
by zero is zero (`x / 0 = 0`): the estimators `ω̂_rs = m_rs / (n_r n_s)` and `θ̂_i = k_i / κ_{g_i}`
are `0` for an empty group or a group of total degree `0`, where the paper leaves them undefined,
and so are the terms of the objectives and of `p_K` with a zero denominator. A power
`ω^{m_rs / 2}` is a real power, with `0 ^ 0 = 1`. The models read a negative rate as `0`
(`Real.toNNReal`); the theorems take nonnegative parameters. The likelihoods and the models read
`ω` at `(g_i, g_j)` for `i < j` only, so they are the paper's for a symmetric `ω`, which the
theorems that need it assume. The groups are numbered from `0`. -/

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
