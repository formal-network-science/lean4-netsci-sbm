module

public import Sbm.Karrer2011.Model
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-! # Section I and footnote 1: the stochastic blockmodel of simple graphs

The simplest stochastic blockmodel of the introduction: each pair of vertices `i < j` is joined by
an edge independently with probability `ψ_{g_i g_j}`. Here: its probability of a simple graph, a
probability distribution; a diagonal `ψ` produces disconnected networks; the planted partition
model is the case `ψ_rr = p`, `ψ_rs = q`; with one group per vertex, the model reproduces any
network (footnote 1). Also, from Section II: for a sparse graph, the probability of an edge and the
expected number of edges of a pair become equal. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset Filter Topology

namespace Karrer2011

variable {n K : ℕ}

/-- `P(G | ψ, g) = ∏_{i<j} ψ_{g_i g_j}^{[ij ∈ G]} (1 - ψ_{g_i g_j})^{[ij ∉ G]}`, the probability
of the simple graph `G` in the stochastic blockmodel of the introduction. -/
noncomputable def simpleSBMProb (ψ : Fin K → Fin K → ℝ) (g : Fin n → Fin K)
    (G : SimpleGraph (Fin n)) : ℝ := by
  classical
  exact ∏ i, ∏ j with i < j, if G.Adj i j then ψ (g i) (g j) else 1 - ψ (g i) (g j)

/-- The probabilities `P(G | ψ, g)` of the simple graphs sum to one. -/
theorem sum_simpleSBMProb (ψ : Fin K → Fin K → ℝ) (g : Fin n → Fin K) :
    ∑ G : SimpleGraph (Fin n), simpleSBMProb ψ g G = 1 := by
  sorry

/-- **Section I** (`karrer2011:diag-disconnected`): a diagonal matrix `ψ` produces disconnected
networks: when two groups are nonempty, every simple graph of positive probability is
disconnected. -/
theorem introduction_diagDisconnected {ψ : Fin K → Fin K → ℝ} (hdiag : ∀ r s, r ≠ s → ψ r s = 0)
    {g : Fin n → Fin K} (hg : ∃ i j, g i ≠ g j) (G : SimpleGraph (Fin n))
    (hG : simpleSBMProb ψ g G ≠ 0) : ¬ G.Connected := by
  sorry

/-- The planted partition model (Condon–Karp): an edge with probability `p` inside the groups and
`q` between them. -/
noncomputable def plantedPartitionProb (p q : ℝ) (g : Fin n → Fin K) (G : SimpleGraph (Fin n)) :
    ℝ := by
  classical
  exact ∏ i, ∏ j with i < j,
    if g i = g j then (if G.Adj i j then p else 1 - p) else (if G.Adj i j then q else 1 - q)

/-- **Section I** (`karrer2011:planted-partition`): the planted partition model is the
blockmodel with `ψ_rr = p` and `ψ_rs = q` for `r ≠ s`. -/
theorem introduction_plantedPartition (p q : ℝ) (g : Fin n → Fin K) (G : SimpleGraph (Fin n)) :
    plantedPartitionProb p q g G = simpleSBMProb (fun r s => if r = s then p else q) g G := by
  sorry

/-- **Footnote 1** (`karrer2011:note1`): with as many groups as vertices, one vertex per group,
and `ψ_ij` one or zero as `i` and `j` are joined or not, the blockmodel gives the network
probability one. -/
theorem introduction_note1 (G : SimpleGraph (Fin n)) :
    letI := Classical.decRel G.Adj
    simpleSBMProb (fun i j => if G.Adj i j then 1 else 0) id G = 1 := by
  sorry

/-- **Section II** (`karrer2011:sparse-limit`): for a Poisson number of edges of mean `x`, the
probability of an edge, `1 - exp (-x)`, and the expected number of edges, `x`, become equal as
`x → 0`. -/
theorem sectionII_sparseLimit :
    (∀ x : ℝ, 0 ≤ x → (poissonMeasure x.toNNReal).real {k | 1 ≤ k} = 1 - Real.exp (-x) ∧
        ∫ k, (k : ℝ) ∂(poissonMeasure x.toNNReal) = x) ∧
      Tendsto (fun x => (poissonMeasure x.toNNReal).real {k | 1 ≤ k} / x) (𝓝[>] 0) (𝓝 1) := by
  sorry

end Karrer2011
