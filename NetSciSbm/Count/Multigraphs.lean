module

public import NetSciSbm.Count.Basic
public import NetworkScience.ForMathlib.Algebra.BigOperators.Sym2
public import NetworkScience.ForMathlib.Combinatorics.ClassCount

/-! # The number of multigraphs with given block counts

`Multigraph.card_blockEdges_eq`: the multigraphs on `V`, parallel edges and self-loops allowed,
whose block counts are `e` (symmetric, with an even diagonal) number
`∏_{r > s} ((n_r n_s, e_rs)) ∏_r ((((n_r, 2)), e_rr / 2))`, `((N, m)) = C(N + m - 1, m)` being the
number of multisets of `m` elements of a set of `N` (Peixoto 2012, Eqs. (22)–(23)). A multigraph is
the multiset of its edges, the edges of each class of pairs of blocks form a multiset of the
unordered pairs of vertices of that class, and the classes are independent.

T. P. Peixoto, *Entropy of stochastic blockmodel ensembles*, Physical Review E 85, 056122 (2012). -/

@[expose] public section

open Finset

namespace NetworkScience

namespace Multigraph

variable {V β : Type*} [Fintype V] [DecidableEq V] [Fintype β] [DecidableEq β]

omit [Fintype β] in
/-- The multiplicities of the multigraph of a multiset of edges, summed over a set of unordered
pairs, are the number of its edges in that set. -/
private theorem sum_mult_filter (m : Multiset (Sym2 V)) (P : Sym2 V → Prop) [DecidablePred P] :
    ∑ z with P z, (equivMultiset.symm m).mult z = Multiset.card (m.filter P) := by
  calc ∑ z with P z, (equivMultiset.symm m).mult z
      = ∑ z, (m.filter P).count z := by
        rw [sum_filter]
        refine sum_congr rfl fun z _ => ?_
        rw [equivMultiset_symm_mult, Multiset.count_filter]
    _ = ∑ z ∈ (m.filter P).toFinset, (m.filter P).count z :=
        (sum_subset (subset_univ _) fun z _ hz =>
          Multiset.count_eq_zero.2 fun h => hz (Multiset.mem_toFinset.2 h)).symm
    _ = Multiset.card (m.filter P) := Multiset.toFinset_sum_count_eq _

/-- The multigraphs with block counts `e` are counted class by class: the number of multisets of
`blockPairEdges e x` edges on the unordered pairs of vertices of the class `x`. -/
theorem card_blockEdges_eq_prod_sym2 (b : V → β) {e : β → β → ℕ} (hsymm : ∀ r s, e r s = e s r)
    (heven : ∀ r, Even (e r r)) :
    Nat.card {G : Multigraph V // ∀ r s, G.blockEdges b r s = e r s} =
      ∏ x : Sym2 β, (#{z : Sym2 V | z.map b = x}).multichoose (blockPairEdges e hsymm x) := by
  rw [← natCard_multiset_filter_card_fiber_eq univ (Sym2.map b) (blockPairEdges e hsymm)]
  refine Nat.card_congr (equivMultiset.subtypeEquiv fun G => ?_)
  rw [blockEdges_eq_iff G b hsymm heven]
  simp only [mem_univ, implies_true, true_and]
  refine forall_congr' fun x => ?_
  rw [← sum_mult_filter, Equiv.symm_apply_apply]

/-- **Peixoto (2012), Eqs. (22)–(23)**: the multigraphs on `V` (parallel edges and self-loops
allowed) whose block counts are `e`, symmetric with an even diagonal, number
`∏_{r > s} ((n_r n_s, e_rs)) ∏_r ((((n_r, 2)), e_rr / 2))`: the `e_rs` edges between blocks
`r ≠ s` are placed on the `n_r n_s` pairs of vertices, and the `e_rr / 2` edges inside block `r`
on its `((n_r, 2)) = n_r (n_r + 1) / 2` pairs, self-loops included. -/
theorem card_blockEdges_eq [LinearOrder β] (b : V → β) {e : β → β → ℕ}
    (hsymm : ∀ r s, e r s = e s r) (heven : ∀ r, Even (e r r)) :
    Nat.card {G : Multigraph V // ∀ r s, G.blockEdges b r s = e r s} =
      (∏ r, ∏ s with s < r, (blockSize b r * blockSize b s).multichoose (e r s)) *
        ∏ r, ((blockSize b r).multichoose 2).multichoose (e r r / 2) := by
  obtain rfl : ‹DecidableEq β› = LinearOrder.toDecidableEq := Subsingleton.elim _ _
  rw [card_blockEdges_eq_prod_sym2 b hsymm heven, Fintype.prod_sym2_eq]
  congr 1
  · refine prod_congr rfl fun r _ => prod_congr rfl fun s hs => ?_
    have hsr : s < r := (mem_filter.1 hs).2
    rw [blockPairEdges_mk, ite_eq_right hsr.ne', card_sym2_map_eq_of_ne b hsr.ne']
  · refine prod_congr rfl fun r _ => ?_
    rw [blockPairEdges_mk, ite_eq_left rfl, card_sym2_map_eq_self]

end Multigraph

end NetworkScience
