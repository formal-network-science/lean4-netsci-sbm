module

public import Sbm.Karrer2011.Regroup
public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-! # Section II: the standard stochastic blockmodel

The likelihood of the standard blockmodel regrouped by blocks (Eq. (2)), its logarithm (Eq. (4)),
its maximum over the parameters (Eq. (5)) and its value there, the objective `L(G | g)` of Eq. (6)
as the profile log-likelihood, its forms as a Kullback–Leibler divergence (Eqs. (7), (8)), and the
modularity with the two null models (Eqs. (9)–(13)). -/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset

namespace Karrer2011

variable {n K : ℕ}

/-- The number of edges between groups `r` and `s`: the edges between vertices `i < j` whose
groups are `r` and `s` in either order, and, when `r = s`, the self-edges of the vertices of
`r`. -/
def edgesBetween (A : Fin n → Fin n → ℕ) (g : Fin n → Fin K) (r s : Fin K) : ℕ :=
  (∑ i, ∑ j with i < j, if Sym2.mk (g i, g j) = Sym2.mk (r, s) then A i j else 0) +
    if r = s then ∑ i with g i = r, A i i / 2 else 0

/-- **Equation (3)** (`karrer2011:eq:defsmrs`): `m_rs` is the number of edges between groups `r`
and `s`, or twice that number if `r = s`. -/
theorem equation3 {A : Fin n → Fin n → ℕ} (hA : IsAdj A) (g : Fin n → Fin K) (r s : Fin K) :
    blockEdges A g r s = if r = s then 2 * edgesBetween A g r s else edgesBetween A g r s := by
  sorry

/-- **Section II** (`karrer2011:total-edges`): `m = ½ ∑_rs m_rs` is the number of edges of the
network. -/
theorem sectionII_totalEdges {A : Fin n → Fin n → ℕ} (hA : IsAdj A) (g : Fin n → Fin K) :
    2 * numEdges A = ∑ r, ∑ s, blockEdges A g r s := by
  sorry

/-- **Equation (2)** (`karrer2011:eq:likely2`): for a symmetric `ω`, the likelihood of Eq. (1)
regrouped by blocks. -/
theorem equation2 {A : Fin n → Fin n → ℕ} (hA : IsAdj A) {ω : Fin K → Fin K → ℝ}
    (hsym : ∀ r s, ω r s = ω s r) (hω : ∀ r s, 0 ≤ ω r s) (g : Fin n → Fin K) :
    likelihoodNDC A ω g =
      (normalizer A : ℝ)⁻¹ * ∏ r, ∏ s, ω r s ^ ((blockEdges A g r s : ℝ) / 2) *
        Real.exp (-(1 / 2 * ((groupSize g r : ℝ) * groupSize g s * ω r s))) := by
  rw [likelihoodNDC, prod_poisson_pairs A (rate := fun i j => ω (g i) (g j)) (fun i j => hsym _ _),
    prod_lt_mul_prod_diag_eq_rpow hA hsym hω g, mul_assoc]
  congr 1
  simp_rw [Finset.prod_mul_distrib, ← Real.exp_sum]
  congr 2
  rw [sum_pairs_eq_sum_groupSize g ω, Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [nsmul_eq_mul]; push_cast; ring

/-- **Equation (4)** (`karrer2011:eq:loglikely0`): the logarithm of the likelihood, up to a term
that depends on the multigraph alone. The paper writes `log P(G | ω, g)` for the right-hand side;
the identity holds for `2 log P(G | ω, g)`: the factor `1/2` that the paper drops is a factor,
not an additive constant. The maximum is at the same parameters. Stated for nonnegative `ω` that
is positive wherever `m_rs > 0`, which contains the paper's positive `ω` (where `log ω_rs` is
defined) and the maximum-likelihood `ω̂` of Eq. (5). -/
theorem equation4 {A : Fin n → Fin n → ℕ} (hA : IsAdj A) {ω : Fin K → Fin K → ℝ}
    (hsym : ∀ r s, ω r s = ω s r) (hω : ∀ r s, 0 ≤ ω r s) (g : Fin n → Fin K)
    (hpos : ∀ r s, 0 < blockEdges A g r s → 0 < ω r s) :
    2 * Real.log (likelihoodNDC A ω g) =
      (∑ r, ∑ s, ((blockEdges A g r s : ℝ) * Real.log (ω r s) -
        (groupSize g r : ℝ) * groupSize g s * ω r s)) - 2 * Real.log (normalizer A) := by
  sorry

/-- **Equation (5)** (`karrer2011:eq:5`): `ω̂_rs = m_rs / (n_r n_s)` maximizes the
likelihood of the standard blockmodel over the symmetric nonnegative parameters. -/
theorem equation5 {A : Fin n → Fin n → ℕ} (hA : IsAdj A) (g : Fin n → Fin K)
    {ω : Fin K → Fin K → ℝ} (hsym : ∀ r s, ω r s = ω s r) (hω : ∀ r s, 0 ≤ ω r s) :
    likelihoodNDC A ω g ≤ likelihoodNDC A (omegaHatNDC A g) g := by
  sorry

/-- The parameters `ω̂` of Eq. (5) are symmetric and nonnegative. -/
theorem omegaHatNDC_symm_nonneg {A : Fin n → Fin n → ℕ} (hA : IsAdj A) (g : Fin n → Fin K) :
    (∀ r s, omegaHatNDC A g r s = omegaHatNDC A g s r) ∧ ∀ r s, 0 ≤ omegaHatNDC A g r s := by
  sorry

/-- **Section II** (`karrer2011:value-ndc`): the value of the right-hand side of Eq. (4) at
`ω̂` is `∑_rs m_rs log (m_rs / (n_r n_s)) - 2m`. -/
theorem sectionII_maxValue {A : Fin n → Fin n → ℕ} (hA : IsAdj A) (g : Fin n → Fin K) :
    ∑ r, ∑ s, ((blockEdges A g r s : ℝ) * Real.log (omegaHatNDC A g r s) -
        (groupSize g r : ℝ) * groupSize g s * omegaHatNDC A g r s) =
      objectiveNDC A g - 2 * numEdges A := by
  sorry

/-- **Equation (6)** (`karrer2011:eq:loglikely1`): the maximum of the log-likelihood over the
parameters is `L(G | g) / 2`, up to a term that depends on the multigraph alone. -/
theorem equation6 {A : Fin n → Fin n → ℕ} (hA : IsAdj A) (g : Fin n → Fin K) :
    Real.log (likelihoodNDC A (omegaHatNDC A g) g) =
      objectiveNDC A g / 2 - numEdges A - Real.log (normalizer A) := by
  sorry

/-- **Section II** (`karrer2011:profile-ndc`): the maximum of `L(G | g)` over the group
assignments gives the most likely assignment: an assignment `g` of largest objective, with its
parameters `ω̂`, maximizes the likelihood over all assignments and all symmetric nonnegative
parameters. -/
theorem sectionII_mostLikely {A : Fin n → Fin n → ℕ} (hA : IsAdj A) {g : Fin n → Fin K}
    (hg : ∀ g' : Fin n → Fin K, objectiveNDC A g' ≤ objectiveNDC A g) (g' : Fin n → Fin K)
    {ω : Fin K → Fin K → ℝ} (hsym : ∀ r s, ω r s = ω s r) (hω : ∀ r s, 0 ≤ ω r s) :
    likelihoodNDC A ω g' ≤ likelihoodNDC A (omegaHatNDC A g) g := by
  sorry

/-- The Kullback–Leibler divergence `∑_rs p(r,s) log (p(r,s) / q(r,s))` of `p` from `q`, for
distributions on pairs of groups. -/
noncomputable def klDivergence (p q : Fin K → Fin K → ℝ) : ℝ :=
  ∑ r, ∑ s, p r s * Real.log (p r s / q r s)

/-- `p_1(r, s) = n_r n_s / n²`, the distribution of the groups at the ends of an edge placed at
random without regard for the groups. -/
noncomputable def randomEndDist (g : Fin n → Fin K) (r s : Fin K) : ℝ :=
  (groupSize g r : ℝ) * groupSize g s / (n : ℝ) ^ 2

/-- **Equation (7)** (`karrer2011:eq:kl`): `L(G | g)` up to a positive factor and an additive
constant, `∑_rs (m_rs / 2m) log ((m_rs / 2m) / (n_r n_s / n²)) = L(G | g) / 2m + log (n² / 2m)`. -/
theorem equation7 {A : Fin n → Fin n → ℕ} (hA : IsAdj A) (hm : 0 < numEdges A)
    (g : Fin n → Fin K) :
    ∑ r, ∑ s, edgeEndDist A g r s *
        Real.log (edgeEndDist A g r s / ((groupSize g r : ℝ) * groupSize g s / (n : ℝ) ^ 2)) =
      objectiveNDC A g / (2 * numEdges A) + Real.log ((n : ℝ) ^ 2 / (2 * numEdges A)) := by
  sorry

/-- **Equation (8)** (`karrer2011:eq:8`): the left-hand side of Eq. (7) is the Kullback–Leibler
divergence of `p_K` from `p_1`, which is a probability distribution. -/
theorem equation8 {A : Fin n → Fin n → ℕ} (hA : IsAdj A) (hm : 0 < numEdges A)
    (g : Fin n → Fin K) :
    klDivergence (edgeEndDist A g) (randomEndDist g) =
        objectiveNDC A g / (2 * numEdges A) + Real.log ((n : ℝ) ^ 2 / (2 * numEdges A)) ∧
      ∑ r, ∑ s, randomEndDist g r s = 1 := by
  sorry

/-- **Section II** (`karrer2011:pk-edge`): `p_K(r, s) = m_rs / 2m` is the joint distribution of
the groups `X`, `Y` at the two ends of an edge chosen uniformly at random, `X` at an end chosen at
random: an edge between `i ≠ j` gives `(g_i, g_j)` and `(g_j, g_i)` with probability `1/2` each, a
self-edge at `i` gives `(g_i, g_i)`. In particular `∑_rs p_K(r, s) = 1`. -/
theorem sectionII_edgeEndDist {A : Fin n → Fin n → ℕ} (hA : IsAdj A) (hm : 0 < numEdges A)
    (g : Fin n → Fin K) :
    (∀ r s, edgeEndDist A g r s =
      ((∑ i, ∑ j with i < j, (A i j : ℝ) *
          ((if g i = r ∧ g j = s then 1 / 2 else 0) + (if g j = r ∧ g i = s then 1 / 2 else 0))) +
        ∑ i, ((A i i / 2 : ℕ) : ℝ) * (if g i = r ∧ g i = s then 1 else 0)) / numEdges A) ∧
      ∑ r, ∑ s, edgeEndDist A g r s = 1 := by
  sorry

/-- **Section II** (`karrer2011:p1-random`): `p_1(r, s)` is the expected distribution of the groups
at the ends of an edge when the edges are placed at random without regard for the groups: in the
blockmodel with a constant `ω = c > 0`, the expected number of edge ends `m_rs` over the expected
`2m` is `n_r n_s / n²`. -/
theorem sectionII_p1Random (hn : 0 < n) {c : ℝ} (hc : 0 < c) (g : Fin n → Fin K) (r s : Fin K) :
    (∑ i, ∑ j, if g i = r ∧ g j = s then ∫ A, (A i j : ℝ) ∂(sbmNDC (fun _ _ => c) g) else 0) /
        (∑ i, ∑ j, ∫ A, (A i j : ℝ) ∂(sbmNDC (fun _ _ => c) g)) =
      randomEndDist g r s := by
  sorry

/-- **Section II** (`karrer2011:kl-asym`): the Kullback–Leibler divergence is not symmetric. -/
theorem sectionII_klNotSymm :
    ∃ p q : Fin 2 → Fin 2 → ℝ, (∀ r s, 0 < p r s) ∧ (∀ r s, 0 < q r s) ∧
      ∑ r, ∑ s, p r s = 1 ∧ ∑ r, ∑ s, q r s = 1 ∧ klDivergence p q ≠ klDivergence q p := by
  sorry

/-- **Section II** (`karrer2011:kl-bits`): with logarithms to base 2, the Kullback–Leibler
divergence is the expected number of extra bits to encode `X` and `Y` with the code lengths
`-log₂ q` of the wrong distribution `q` instead of those of `p`: the cross-entropy minus the
entropy. -/
theorem sectionII_klBits {p q : Fin K → Fin K → ℝ} (hp : ∀ r s, 0 < p r s)
    (hq : ∀ r s, 0 < q r s) :
    (∑ r, ∑ s, p r s * -Real.logb 2 (q r s)) - (∑ r, ∑ s, p r s * -Real.logb 2 (p r s)) =
      klDivergence p q / Real.log 2 := by
  sorry

/-- The modularity `Q(g) = (1/2m) ∑_ij [A_ij - P_ij] δ(g_i, g_j)` with null model `P`, Eq. (9). -/
noncomputable def modularity (A : Fin n → Fin n → ℕ) (g : Fin n → Fin K)
    (P : Fin n → Fin n → ℝ) : ℝ :=
  1 / (2 * numEdges A) * ∑ i, ∑ j, if g i = g j then (A i j - P i j) else 0

/-- **Equation (10)** (`karrer2011:eq:10`): with the constant null model `P_ij = 2m / n²` (the
constant with the network's expected number of edges), the modularity is
`∑_r [p_K(r, r) - p_1(r, r)]`. -/
theorem equation10 {A : Fin n → Fin n → ℕ} (hA : IsAdj A) (hm : 0 < numEdges A)
    (g : Fin n → Fin K) :
    modularity A g (fun _ _ => 2 * numEdges A / (n : ℝ) ^ 2) =
      ∑ r, (edgeEndDist A g r r - randomEndDist g r r) := by
  sorry

/-- **Section II** (`karrer2011:er-poisson`): in the blockmodel with a constant `ω = c`, the
multigraph version of the Erdős–Rényi random graph, the number of edges from a vertex to the
other vertices is Poisson, of mean `(n - 1) c`. (Its degree also counts twice each self-edge,
whose number is Poisson of mean `c / 2`.) -/
theorem sectionII_erPoisson {c : ℝ} (hc : 0 ≤ c) (g : Fin n → Fin K) (i : Fin n) :
    (sbmNDC (fun _ _ => c) g).map (fun A => ∑ j with j ≠ i, A i j) =
      poissonMeasure (((n : ℝ) - 1) * c).toNNReal := by
  sorry

/-- **Section II** (`karrer2011:degree-null`): the null model `P_ij = k_i k_j / 2m` fixes the
expected degrees to those of the network: `∑_j k_i k_j / 2m = k_i`. -/
theorem sectionII_degreeNullModel {A : Fin n → Fin n → ℕ} (hA : IsAdj A) (hm : 0 < numEdges A)
    (i : Fin n) :
    ∑ j, (degree A i : ℝ) * degree A j / (2 * numEdges A) = degree A i := by
  sorry

/-- **Equation (11)** (`karrer2011:eq:11`): with the null model `P_ij = k_i k_j / 2m`, the
distribution of the groups at the ends of an edge is `κ_r κ_s / (2m)²`. -/
theorem equation11 {A : Fin n → Fin n → ℕ} (hA : IsAdj A) (hm : 0 < numEdges A)
    (g : Fin n → Fin K) (r s : Fin K) :
    (∑ i, ∑ j, if g i = r ∧ g j = s then
        (degree A i : ℝ) * degree A j / (2 * numEdges A) else 0) / (2 * numEdges A) =
      (groupDegree A g r : ℝ) / (2 * numEdges A) * (groupDegree A g s / (2 * numEdges A)) := by
  sorry

/-- **Equation (12)** (`karrer2011:eq:defskappa`): `κ_r = ∑_s m_rs`, the number of edge ends
(stubs) at the vertices of group `r`, which counts two stubs for each edge inside `r`. -/
theorem equation12 (A : Fin n → Fin n → ℕ) (g : Fin n → Fin K) (r : Fin K) :
    groupDegree A g r = ∑ s, blockEdges A g r s := by
  sorry

/-- **Equation (13)** (`karrer2011:eq:13`): with the null model `P_ij = k_i k_j / 2m`, the
modularity is `∑_r [p_K(r, r) - p_degree(r, r)]`. -/
theorem equation13 {A : Fin n → Fin n → ℕ} (hA : IsAdj A) (hm : 0 < numEdges A)
    (g : Fin n → Fin K) :
    modularity A g (fun i j => (degree A i : ℝ) * degree A j / (2 * numEdges A)) =
      ∑ r, (edgeEndDist A g r r -
        (groupDegree A g r : ℝ) / (2 * numEdges A) * (groupDegree A g r / (2 * numEdges A))) := by
  sorry

end Karrer2011
