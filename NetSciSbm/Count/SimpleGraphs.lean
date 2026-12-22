module

public import NetSciSbm.Count.Basic
public import NetworkScience.ForMathlib.Algebra.BigOperators.Sym2
public import NetworkScience.ForMathlib.Combinatorics.ClassCount

/-! # The number of simple graphs with given block counts

`Multigraph.card_simpleGraph_blockEdges_eq`: the simple graphs on `V` whose block counts are `e`
(symmetric, with an even diagonal) number `∏_{r > s} C(n_r n_s, e_rs) ∏_r C(C(n_r, 2), e_rr / 2)`
(Peixoto 2012, Eqs. (1)–(2)). A simple graph is the set of its edges, unordered pairs of distinct
vertices; the edges of each class of pairs of blocks are a subset of the pairs of that class, and
the classes are independent.

T. P. Peixoto, *Entropy of stochastic blockmodel ensembles*, Physical Review E 85, 056122 (2012). -/

@[expose] public section

open Finset

namespace NetworkScience

namespace Multigraph

variable {V β : Type*} [Fintype V] [DecidableEq V] [Fintype β] [DecidableEq β]

omit [DecidableEq V] [Fintype β] [DecidableEq β] in
/-- The multiplicities of a simple graph, summed over a set of unordered pairs, are the number of
its edges in that set. -/
private theorem sum_mult_ofSimpleGraph (H : SimpleGraph V) [DecidableRel H.Adj]
    (P : Sym2 V → Prop) [DecidablePred P] :
    ∑ z with P z, (ofSimpleGraph H).mult z = #{z ∈ H.edgeFinset | P z} := by
  rw [card_eq_sum_ones, sum_filter, sum_filter,
    ← sum_subset (subset_univ H.edgeFinset) fun z _ hz => ?_]
  · refine sum_congr rfl fun z hz => ?_
    rw [SimpleGraph.mem_edgeFinset] at hz
    simp [ofSimpleGraph, hz]
  · rw [SimpleGraph.mem_edgeFinset] at hz
    simp [ofSimpleGraph, hz]

open scoped Classical in
/-- The simple graphs with block counts `e` are counted class by class: the number of subsets of
`blockPairEdges e x` of the unordered pairs of distinct vertices of the class `x`. -/
theorem card_simpleGraph_blockEdges_eq_prod_sym2 (b : V → β) {e : β → β → ℕ}
    (hsymm : ∀ r s, e r s = e s r) (heven : ∀ r, Even (e r r)) :
    Nat.card {H : SimpleGraph V // ∀ r s, (ofSimpleGraph H).blockEdges b r s = e r s} =
      ∏ x : Sym2 β,
        (#{z : Sym2 V | ¬ z.IsDiag ∧ z.map b = x}).choose (blockPairEdges e hsymm x) := by
  set U : Finset (Sym2 V) := {z | ¬ z.IsDiag} with hU
  have hfib : ∀ x : Sym2 β, ({z ∈ U | z.map b = x} : Finset (Sym2 V)) =
      ({z : Sym2 V | ¬ z.IsDiag ∧ z.map b = x} : Finset (Sym2 V)) := fun x => by
    refine Finset.ext fun z => ?_
    simp only [hU, mem_filter, mem_univ, true_and]
  rw [prod_congr rfl fun x _ => by rw [← hfib x],
    ← card_powerset_filter_card_fiber_eq U (Sym2.map b) (blockPairEdges e hsymm),
    ← Nat.card_eq_finsetCard]
  refine Nat.card_congr
    { toFun := fun H => ⟨H.1.edgeFinset, ?_⟩
      invFun := fun F => ⟨SimpleGraph.fromEdgeSet (F.1 : Set (Sym2 V)), ?_⟩
      left_inv := fun H => ?_
      right_inv := fun F => ?_ }
  · have hH := (blockEdges_eq_iff _ b hsymm heven).1 H.2
    rw [mem_filter, mem_powerset]
    refine ⟨fun z hz => ?_, fun x => ?_⟩
    · simpa [hU] using SimpleGraph.not_isDiag_of_mem_edgeSet _ (SimpleGraph.mem_edgeFinset.1 hz)
    · rw [← hH x, sum_mult_ofSimpleGraph]
  · have hF := mem_filter.1 F.2
    have hdiag : ∀ z ∈ F.1, ¬ z.IsDiag := fun z hz => by
      simpa [hU] using mem_powerset.1 hF.1 hz
    refine (blockEdges_eq_iff _ b hsymm heven).2 fun x => ?_
    rw [sum_mult_ofSimpleGraph, ← hF.2 x]
    congr 1
    ext z
    simp only [mem_filter, SimpleGraph.mem_edgeFinset, SimpleGraph.edgeSet_fromEdgeSet,
      Set.mem_sdiff, mem_coe, Sym2.mem_diagSet]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, hdiag z h.1⟩, h.2⟩⟩
  · ext i j
    simp only [SimpleGraph.fromEdgeSet_adj, SimpleGraph.mem_edgeFinset,
      SimpleGraph.mem_edgeSet, mem_coe]
    exact ⟨fun h => h.1, fun h => ⟨h, H.1.ne_of_adj h⟩⟩
  · have hF := mem_filter.1 F.2
    have hdiag : ∀ z ∈ F.1, ¬ z.IsDiag := fun z hz => by
      simpa [hU] using mem_powerset.1 hF.1 hz
    ext z
    simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.edgeSet_fromEdgeSet, Set.mem_sdiff,
      mem_coe, Sym2.mem_diagSet]
    exact ⟨fun h => h.1, fun h => ⟨h, hdiag z h⟩⟩

open scoped Classical in
/-- **Peixoto (2012), Eqs. (1)–(2)**: the simple graphs on `V` whose block counts are `e`,
symmetric with an even diagonal, number `∏_{r > s} C(n_r n_s, e_rs) ∏_r C(C(n_r, 2), e_rr / 2)`:
the `e_rs` edges between blocks `r ≠ s` are chosen among the `n_r n_s` pairs of vertices, and the
`e_rr / 2` edges inside block `r` among its `C(n_r, 2)` pairs. -/
theorem card_simpleGraph_blockEdges_eq [LinearOrder β] (b : V → β) {e : β → β → ℕ}
    (hsymm : ∀ r s, e r s = e s r) (heven : ∀ r, Even (e r r)) :
    Nat.card {H : SimpleGraph V // ∀ r s, (ofSimpleGraph H).blockEdges b r s = e r s} =
      (∏ r, ∏ s with s < r, (blockSize b r * blockSize b s).choose (e r s)) *
        ∏ r, ((blockSize b r).choose 2).choose (e r r / 2) := by
  rw [card_simpleGraph_blockEdges_eq_prod_sym2 b hsymm heven, Fintype.prod_sym2_eq]
  congr 1
  · refine prod_congr rfl fun r _ => prod_congr rfl fun s hs => ?_
    have hsr : s < r := (mem_filter.1 hs).2
    rw [blockPairEdges_mk, ite_eq_right hsr.ne', card_not_isDiag_sym2_map_eq_of_ne b hsr.ne']
  · refine prod_congr rfl fun r _ => ?_
    rw [blockPairEdges_mk, ite_eq_left rfl, card_not_isDiag_sym2_map_eq_self]

end Multigraph

end NetworkScience
