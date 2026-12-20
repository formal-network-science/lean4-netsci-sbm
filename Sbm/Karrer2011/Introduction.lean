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
  classical
  set S : Finset (Fin n × Fin n) := univ.filter fun p => p.1 < p.2 with hS
  have hprob : ∀ G : SimpleGraph (Fin n), simpleSBMProb ψ g G =
      ∏ p ∈ S, if G.Adj p.1 p.2 then ψ (g p.1) (g p.2) else 1 - ψ (g p.1) (g p.2) := by
    intro G
    unfold simpleSBMProb
    rw [hS, prod_filter, Fintype.prod_prod_type]
    refine prod_congr rfl fun i _ => ?_
    rw [prod_filter]
  have h1 : (1 : ℝ) = ∏ p ∈ S, (ψ (g p.1) (g p.2) + (1 - ψ (g p.1) (g p.2))) := by simp
  rw [h1, prod_add]
  simp_rw [hprob, prod_ite]
  refine sum_bij' (fun G _ => S.filter fun p => G.Adj p.1 p.2)
    (fun t _ => SimpleGraph.fromRel fun i j => (i, j) ∈ t) (fun G _ => ?_) (fun t _ => ?_)
    (fun G _ => ?_) (fun t ht => ?_) (fun G _ => ?_)
  · exact mem_powerset.mpr (filter_subset _ _)
  · exact mem_univ _
  · ext i j
    simp only [SimpleGraph.fromRel_adj, mem_filter, hS, mem_univ, true_and]
    constructor
    · rintro ⟨_, ⟨_, h⟩ | ⟨_, h⟩⟩
      · exact h
      · exact h.symm
    · intro h
      refine ⟨G.ne_of_adj h, ?_⟩
      rcases lt_or_gt_of_ne (G.ne_of_adj h) with hlt | hlt
      · exact Or.inl ⟨hlt, h⟩
      · exact Or.inr ⟨hlt, h.symm⟩
  · have ht' := mem_powerset.mp ht
    ext ⟨i, j⟩
    simp only [SimpleGraph.fromRel_adj, mem_filter]
    constructor
    · rintro ⟨hS', _, h | h⟩
      · exact h
      · have h1 := (mem_filter.mp (ht' h)).2
        have h2 := (mem_filter.mp hS').2
        exact absurd (h1.trans h2) (lt_irrefl _)
    · intro h
      have h2 := (mem_filter.mp (ht' h)).2
      exact ⟨ht' h, h2.ne, Or.inl h⟩
  · rw [filter_not]

/-- **Section I** (`karrer2011:diag-disconnected`): a diagonal matrix `ψ` produces disconnected
networks: when two groups are nonempty, every simple graph of positive probability is
disconnected. -/
theorem introduction_diagDisconnected {ψ : Fin K → Fin K → ℝ} (hdiag : ∀ r s, r ≠ s → ψ r s = 0)
    {g : Fin n → Fin K} (hg : ∃ i j, g i ≠ g j) (G : SimpleGraph (Fin n))
    (hG : simpleSBMProb ψ g G ≠ 0) : ¬ G.Connected := by
  obtain ⟨i, j, hij⟩ := hg
  have hedge : ∀ a b, G.Adj a b → g a = g b := by
    intro a b hab
    by_contra hne
    apply hG
    unfold simpleSBMProb
    rcases lt_or_gt_of_ne (G.ne_of_adj hab) with h | h
    · refine prod_eq_zero (mem_univ a) (prod_eq_zero (mem_filter.mpr ⟨mem_univ b, h⟩) ?_)
      simp [hab, hdiag _ _ hne]
    · refine prod_eq_zero (mem_univ b) (prod_eq_zero (mem_filter.mpr ⟨mem_univ a, h⟩) ?_)
      simp [hab.symm, hdiag _ _ (Ne.symm hne)]
  intro hconn
  apply hij
  obtain ⟨w⟩ := hconn.preconnected i j
  clear hij
  induction w with
  | nil => rfl
  | cons h _ ih => exact (hedge _ _ h).trans ih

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
  unfold plantedPartitionProb simpleSBMProb
  refine prod_congr rfl fun i _ => prod_congr rfl fun j _ => ?_
  by_cases h : g i = g j <;> simp [h]

/-- **Footnote 1** (`karrer2011:note1`): with as many groups as vertices, one vertex per group,
and `ψ_ij` one or zero as `i` and `j` are joined or not, the blockmodel gives the network
probability one. -/
theorem introduction_note1 (G : SimpleGraph (Fin n)) :
    letI := Classical.decRel G.Adj
    simpleSBMProb (fun i j => if G.Adj i j then 1 else 0) id G = 1 := by
  unfold simpleSBMProb
  refine prod_eq_one fun i _ => prod_eq_one fun j _ => ?_
  by_cases h : G.Adj i j <;> simp [h]

/-- **Section II** (`karrer2011:sparse-limit`): for a Poisson number of edges of mean `x`, the
probability of an edge, `1 - exp (-x)`, and the expected number of edges, `x`, become equal as
`x → 0`. -/
theorem sectionII_sparseLimit :
    (∀ x : ℝ, 0 ≤ x → (poissonMeasure x.toNNReal).real {k | 1 ≤ k} = 1 - Real.exp (-x) ∧
        ∫ k, (k : ℝ) ∂(poissonMeasure x.toNNReal) = x) ∧
      Tendsto (fun x => (poissonMeasure x.toNNReal).real {k | 1 ≤ k} / x) (𝓝[>] 0) (𝓝 1) := by
  have hprob : ∀ x : ℝ, 0 ≤ x → (poissonMeasure x.toNNReal).real {k | 1 ≤ k} = 1 - Real.exp (-x) :=
    fun x hx => by rw [poissonMeasure_real_one_le, Real.coe_toNNReal _ hx]
  refine ⟨fun x hx => ⟨hprob x hx, ?_⟩, ?_⟩
  · rw [integral_natCast_poissonMeasure, Real.coe_toNNReal _ hx]
  · have hderiv : HasDerivAt (fun x => 1 - Real.exp (-x)) 1 0 := by
      simpa using ((Real.hasDerivAt_exp (-0)).comp 0 (hasDerivAt_neg 0)).const_sub 1
    refine hderiv.tendsto_slope_zero_right.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
    rw [hprob x hx.le, smul_eq_mul, zero_add, neg_zero, Real.exp_zero, sub_self, sub_zero,
      inv_mul_eq_div]

end Karrer2011
