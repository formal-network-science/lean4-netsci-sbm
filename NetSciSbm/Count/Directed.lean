module

public import NetworkScience.Multigraph.Directed
public import NetworkScience.ForMathlib.Combinatorics.ClassCount

/-! # The number of directed graphs with given block counts

The block counts `e_rs` of a directed graph count its edges from block `r` to block `s`, the edges
inside `r` once. An ordered pair of vertices `(i, j)` is in the class `(b i, b j)`, which has
`n_r n_s` pairs, and the edges of the different classes are chosen independently (Peixoto 2012,
Eqs. (8) and (27)).

* `Directed.card_blockEdges_eq`: the directed multigraphs (parallel edges and self-loops allowed)
  with block counts `e` number `∏_rs ((n_r n_s, e_rs))`.
* `Directed.card_digraph_blockEdges_eq`: the digraphs (at most one edge from a vertex to a vertex,
  self-loops allowed) with block counts `e` number `∏_rs C(n_r n_s, e_rs)`.
* `Directed.card_digraph_loopless_blockEdges_eq`: without self-loops, the factors inside a block
  are `C(n_r (n_r - 1), e_rr)`.

T. P. Peixoto, *Entropy of stochastic blockmodel ensembles*, Physical Review E 85, 056122 (2012). -/

@[expose] public section

open Finset

namespace NetworkScience

namespace Multigraph

namespace Directed

variable {V β : Type*} [Fintype V] [DecidableEq V] [Fintype β] [DecidableEq β]

omit [DecidableEq V] [Fintype β] in
/-- The block counts as a sum over the ordered pairs of vertices of the class `(r, s)`. -/
private theorem blockEdges_eq_sum_filter (G : Directed V) (b : V → β) (r s : β) :
    G.blockEdges b r s = ∑ p : V × V with (b p.1, b p.2) = (r, s), G.adj p.1 p.2 := by
  rw [blockEdges_eq_sum_ite, sum_filter, ← Fintype.sum_prod_type']
  simp only [Prod.mk.injEq]

omit [DecidableEq V] [Fintype β] in
/-- The ordered pairs `(i, j)` with `i` in block `r` and `j` in block `s` number `n_r n_s`. -/
private theorem card_filter_prod (b : V → β) (r s : β) :
    #({p | (b p.1, b p.2) = (r, s)} : Finset (V × V)) = blockSize b r * blockSize b s := by
  rw [blockSize, blockSize, ← card_product]
  congr 1
  ext p
  simp

omit [Fintype β] in
/-- The block counts of the directed multigraph of a multiset of ordered pairs: the number of its
pairs in the class `(r, s)`. -/
private theorem blockEdges_equivMultiset_symm (m : Multiset (V × V)) (b : V → β) (r s : β) :
    (equivMultiset.symm m).blockEdges b r s =
      Multiset.card (m.filter fun p => (b p.1, b p.2) = (r, s)) := by
  rw [blockEdges_eq_sum_filter]
  calc ∑ p : V × V with (b p.1, b p.2) = (r, s), (equivMultiset.symm m).adj p.1 p.2
      = ∑ p, (m.filter fun p => (b p.1, b p.2) = (r, s)).count p := by
        rw [sum_filter]
        refine sum_congr rfl fun p _ => ?_
        rw [Multiset.count_filter]
        rfl
    _ = ∑ p ∈ (m.filter fun p => (b p.1, b p.2) = (r, s)).toFinset,
          (m.filter fun p => (b p.1, b p.2) = (r, s)).count p :=
        (sum_subset (subset_univ _) fun p _ hp =>
          Multiset.count_eq_zero.2 fun h => hp (Multiset.mem_toFinset.2 h)).symm
    _ = _ := Multiset.toFinset_sum_count_eq _

/-- **Peixoto (2012), Eq. (27)**: the directed multigraphs on `V` (parallel edges and self-loops
allowed) whose block counts are `e` number `∏_rs ((n_r n_s, e_rs))`, `((N, m)) = C(N + m - 1, m)`:
the `e_rs` edges from block `r` to block `s` are placed on the `n_r n_s` ordered pairs of vertices,
with repetition. -/
theorem card_blockEdges_eq (b : V → β) (e : β → β → ℕ) :
    Nat.card {G : Directed V // ∀ r s, G.blockEdges b r s = e r s} =
      ∏ r, ∏ s, (blockSize b r * blockSize b s).multichoose (e r s) := by
  have h := natCard_multiset_filter_card_fiber_eq (univ : Finset (V × V))
    (fun p => (b p.1, b p.2)) (fun x => e x.1 x.2)
  simp only [mem_univ, implies_true, true_and] at h
  rw [← Fintype.prod_prod_type' (fun r s => (blockSize b r * blockSize b s).multichoose (e r s))]
  simp only [← card_filter_prod]
  rw [← h]
  refine Nat.card_congr (equivMultiset.subtypeEquiv fun G => ?_)
  rw [Prod.forall]
  refine forall₂_congr fun r s => ?_
  rw [← blockEdges_equivMultiset_symm, Equiv.symm_apply_apply]

open scoped Classical in
/-- The digraphs whose edges lie in `U` and whose block counts are `e` are counted class by class:
`C(N_x, e_x)` choices of the edges of the class `x` among its `N_x` ordered pairs in `U`. -/
theorem card_digraph_blockEdges_eq_prod (b : V → β) (e : β → β → ℕ) (U : Finset (V × V)) :
    Nat.card {H : Digraph V // (∀ i j, H.Adj i j → (i, j) ∈ U) ∧
        ∀ r s, (ofDigraph H).blockEdges b r s = e r s} =
      ∏ x : β × β, (#{p ∈ U | (b p.1, b p.2) = x}).choose (e x.1 x.2) := by
  rw [← card_powerset_filter_card_fiber_eq U (fun p : V × V => (b p.1, b p.2))
    (fun x => e x.1 x.2), ← Nat.card_eq_finsetCard]
  have hblock : ∀ (H : Digraph V) [DecidableRel H.Adj] (r s : β),
      (ofDigraph H).blockEdges b r s = #{p ∈ ({p | H.Adj p.1 p.2} : Finset (V × V)) |
        (b p.1, b p.2) = (r, s)} := by
    intro H _ r s
    rw [blockEdges_eq_sum_filter, card_eq_sum_ones, sum_filter, sum_filter, sum_filter]
    refine sum_congr rfl fun p _ => ?_
    by_cases h1 : (b p.1, b p.2) = (r, s) <;> by_cases h2 : H.Adj p.1 p.2 <;>
      simp [ofDigraph, h1, h2]
  refine Nat.card_congr
    { toFun := fun H => ⟨({p | H.1.Adj p.1 p.2} : Finset (V × V)), ?_⟩
      invFun := fun F => ⟨⟨fun i j => (i, j) ∈ F.1⟩, ?_⟩
      left_inv := fun H => ?_
      right_inv := fun F => ?_ }
  · rw [mem_filter, mem_powerset]
    refine ⟨fun p hp => H.2.1 p.1 p.2 (mem_filter.1 hp).2, fun x => ?_⟩
    rw [← H.2.2 x.1 x.2, hblock]
  · have hF := mem_filter.1 F.2
    refine ⟨fun i j h => mem_powerset.1 hF.1 h, fun r s => ?_⟩
    rw [hblock, ← hF.2 (r, s)]
    congr 1
    ext p
    simp
  · ext i j
    simp
  · ext p
    simp

open scoped Classical in
/-- **Peixoto (2012), Eq. (8)**: the digraphs on `V` (at most one edge from a vertex to a vertex,
self-loops allowed) whose block counts are `e` number `∏_rs C(n_r n_s, e_rs)`. -/
theorem card_digraph_blockEdges_eq (b : V → β) (e : β → β → ℕ) :
    Nat.card {H : Digraph V // ∀ r s, (ofDigraph H).blockEdges b r s = e r s} =
      ∏ r, ∏ s, (blockSize b r * blockSize b s).choose (e r s) := by
  have h := card_digraph_blockEdges_eq_prod b e univ
  simp only [mem_univ, implies_true, true_and] at h
  rw [h, Fintype.prod_prod_type]
  refine prod_congr rfl fun r _ => prod_congr rfl fun s _ => ?_
  rw [card_filter_prod]

open scoped Classical in
/-- **Peixoto (2012), Eq. (8)**, for digraphs without self-loops: the digraphs on `V` with no
self-loop whose block counts are `e` number `∏_{r ≠ s} C(n_r n_s, e_rs) ∏_r C(n_r (n_r - 1), e_rr)`.
The paper prints `C(n_r², e_rr)` inside a block for its simple graphs, which have no self-loops;
that is the count with self-loops, `card_digraph_blockEdges_eq`. -/
theorem card_digraph_loopless_blockEdges_eq (b : V → β) (e : β → β → ℕ) :
    Nat.card {H : Digraph V // (∀ i, ¬ H.Adj i i) ∧
        ∀ r s, (ofDigraph H).blockEdges b r s = e r s} =
      (∏ r, ∏ s with s ≠ r, (blockSize b r * blockSize b s).choose (e r s)) *
        ∏ r, (blockSize b r * (blockSize b r - 1)).choose (e r r) := by
  have h := card_digraph_blockEdges_eq_prod b e (univ.filter fun p : V × V => p.1 ≠ p.2)
  have hP : ∀ H : Digraph V,
      ((∀ i j, H.Adj i j → (i, j) ∈ (univ.filter fun p : V × V => p.1 ≠ p.2)) ∧
        ∀ r s, (ofDigraph H).blockEdges b r s = e r s) ↔
        ((∀ i, ¬ H.Adj i i) ∧ ∀ r s, (ofDigraph H).blockEdges b r s = e r s) := by
    intro H
    simp only [mem_filter, mem_univ, true_and]
    refine and_congr_left' ⟨fun h i hi => h i i hi rfl, fun h i j hij hc => ?_⟩
    subst hc
    exact h i hij
  rw [← Nat.card_congr (Equiv.subtypeEquivRight hP), h, Fintype.prod_prod_type,
    ← prod_mul_distrib]
  refine prod_congr rfl fun r _ => ?_
  rw [← prod_erase_mul _ _ (mem_univ r), filter_ne']
  congr 1
  · refine prod_congr rfl fun s hs => ?_
    have hsr : s ≠ r := ne_of_mem_erase hs
    rw [← card_filter_prod]
    congr 2
    ext p
    simp only [mem_filter, mem_univ, true_and, Prod.mk.injEq, and_iff_right_iff_imp, and_imp]
    rintro h1 h2 hp
    exact hsr (h2.symm.trans (hp ▸ h1))
  · have : ({p ∈ (univ.filter fun p : V × V => p.1 ≠ p.2) | (b p.1, b p.2) = (r, r)} :
        Finset (V × V)) = ({i | b i = r} : Finset V).offDiag := by
      ext p
      simp only [mem_filter, mem_univ, true_and, Prod.mk.injEq, mem_offDiag]
      tauto
    rw [this, offDiag_card, blockSize, Nat.mul_sub_one]

end Directed

end Multigraph

end NetworkScience
