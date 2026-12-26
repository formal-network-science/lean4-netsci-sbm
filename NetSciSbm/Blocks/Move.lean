module

public import NetworkScience.Multigraph.Directed
public import NetworkScience.Partition.Basic
import Mathlib.Tactic.Ring

/-! # The block counts when one vertex moves

When vertex `i` moves from its block to block `s`, the partition `b` becomes
`Function.update b i s`, and only the rows and columns of the two blocks change. The identities
below say by how much, with the terms of the two partitions on opposite sides, so that they hold in
`ℕ` and when `s` is the block of `i`. Karrer and Newman (2011), Section III, and Peixoto (2012),
Section VI, update the likelihood after a move with them, as do the samplers of the later papers.

They are stated for a directed multigraph, that is any matrix `A : V → V → ℕ` of numbers of edges
(`⟨A⟩ : Multigraph.Directed V`): the block counts of an undirected multigraph are those of its
adjacency counts, for which the two counts of `edgesToBlock` and `edgesFromBlock` agree
(`edgesFromBlock_eq_edgesToBlock`).

* `sum_filter_update_add`: a sum over the vertices of a block, and `blockSize_update_add`.
* `Directed.blockEdges_eq_add_sum_erase`: a block count split by the vertex `i`.
* `Directed.blockEdges_update_add`: the block counts after the move, and
  `Directed.sum_blockEdges_self_update_add`, the number of edges inside the blocks.
* `Directed.blockOutDegree_update_add`: the degrees of the blocks after the move.

B. Karrer, M. E. J. Newman, *Stochastic blockmodels and community structure in networks*, Physical
Review E 83, 016107 (2011). T. P. Peixoto, *Entropy of stochastic blockmodel ensembles*, Physical
Review E 85, 056122 (2012). -/

@[expose] public section

open Finset

namespace NetworkScience

variable {V β : Type*} [Fintype V] [DecidableEq V] [DecidableEq β]

/-- A sum over the vertices of block `t` when `i` moves to block `s`: `i` leaves its block and joins
`s`. -/
theorem sum_filter_update_add {M : Type*} [AddCommMonoid M] (b : V → β) (i : V) (s t : β)
    (w : V → M) :
    ∑ x with Function.update b i s x = t, w x + (if b i = t then w i else 0) =
      ∑ x with b x = t, w x + if s = t then w i else 0 := by
  simp only [sum_filter]
  rw [← sum_erase_add _ _ (mem_univ i),
    ← sum_erase_add _ (fun x => if b x = t then w x else 0) (mem_univ i), Function.update_self,
    sum_congr rfl fun x hx => by rw [Function.update_of_ne (ne_of_mem_erase hx)]]
  exact add_right_comm _ _ _

/-- The size of block `t` when `i` moves to block `s`. -/
theorem blockSize_update_add (b : V → β) (i : V) (s t : β) :
    blockSize (Function.update b i s) t + (if b i = t then 1 else 0) =
      blockSize b t + if s = t then 1 else 0 := by
  simp only [blockSize, card_eq_sum_ones]
  exact sum_filter_update_add b i s t fun _ => 1

namespace Multigraph.Directed

variable (G : Directed V) (b : V → β) (i : V)

/-- The number of edges from vertex `i` to the other vertices of block `t`. -/
def edgesToBlock (t : β) : ℕ := ∑ j with j ≠ i ∧ b j = t, G.adj i j

/-- The number of edges to vertex `i` from the other vertices of block `t`. -/
def edgesFromBlock (t : β) : ℕ := ∑ j with j ≠ i ∧ b j = t, G.adj j i

/-- For symmetric numbers of edges, those of an undirected multigraph, the edges to `i` from a block
are as many as the edges from `i` to it. -/
theorem edgesFromBlock_eq_edgesToBlock {G : Directed V} (hG : ∀ i j, G.adj i j = G.adj j i)
    (b : V → β) (i : V) : G.edgesFromBlock b i = G.edgesToBlock b i :=
  funext fun _ => sum_congr rfl fun j _ => hG j i

private theorem edgesToBlock_eq_sum_erase (t : β) :
    G.edgesToBlock b i t = ∑ j ∈ univ.erase i, if b j = t then G.adj i j else 0 := by
  rw [edgesToBlock, ← filter_ne', ← sum_filter, filter_filter]

private theorem edgesFromBlock_eq_sum_erase (t : β) :
    G.edgesFromBlock b i t = ∑ j ∈ univ.erase i, if b j = t then G.adj j i else 0 := by
  rw [edgesFromBlock, ← filter_ne', ← sum_filter, filter_filter]

/-- The edges between `i` and the other vertices of a block do not depend on the block of `i`. -/
theorem edgesToBlock_update (s : β) :
    G.edgesToBlock (Function.update b i s) i = G.edgesToBlock b i := by
  funext t
  rw [edgesToBlock_eq_sum_erase, edgesToBlock_eq_sum_erase]
  exact sum_congr rfl fun j hj => by rw [Function.update_of_ne (ne_of_mem_erase hj)]

/-- The edges between `i` and the other vertices of a block do not depend on the block of `i`. -/
theorem edgesFromBlock_update (s : β) :
    G.edgesFromBlock (Function.update b i s) i = G.edgesFromBlock b i := by
  funext t
  rw [edgesFromBlock_eq_sum_erase, edgesFromBlock_eq_sum_erase]
  exact sum_congr rfl fun j hj => by rw [Function.update_of_ne (ne_of_mem_erase hj)]

/-- The block count `e_tu` split by the vertex `i`: the edges from `i` to the other vertices of `u`,
if `i` is in `t`; the edges to `i` from the other vertices of `t`, if `i` is in `u`; the self-loops
of `i`, if it is in both; and the edges between the other vertices. -/
theorem blockEdges_eq_add_sum_erase (t u : β) :
    G.blockEdges b t u =
      (if b i = t then G.edgesToBlock b i u else 0) +
        (if b i = u then G.edgesFromBlock b i t else 0) +
          (if b i = t ∧ b i = u then G.adj i i else 0) +
            ∑ x ∈ univ.erase i, ∑ y ∈ univ.erase i,
              if b x = t ∧ b y = u then G.adj x y else 0 := by
  have hrow : (∑ y ∈ univ.erase i, if b i = t ∧ b y = u then G.adj i y else 0) =
      if b i = t then G.edgesToBlock b i u else 0 := by
    rw [edgesToBlock_eq_sum_erase]
    split_ifs with h <;> simp [h]
  have hcol : (∑ x ∈ univ.erase i, if b x = t ∧ b i = u then G.adj x i else 0) =
      if b i = u then G.edgesFromBlock b i t else 0 := by
    rw [edgesFromBlock_eq_sum_erase]
    split_ifs with h <;> simp [h]
  rw [blockEdges_eq_sum_ite, ← hrow, ← hcol, ← add_sum_erase _ _ (mem_univ i),
    ← add_sum_erase _ _ (mem_univ i),
    sum_congr (s₁ := univ.erase i) rfl fun x _ => (add_sum_erase _ _ (mem_univ i)).symm,
    sum_add_distrib]
  ring

/-- **The block counts when `i` moves to block `s`**: the edges between `i` and the other vertices,
and the self-loops of `i`, leave the row and the column of its block for those of `s`. -/
theorem blockEdges_update_add (s t u : β) :
    G.blockEdges (Function.update b i s) t u +
        ((if b i = t then G.edgesToBlock b i u else 0) +
          (if b i = u then G.edgesFromBlock b i t else 0) +
            if b i = t ∧ b i = u then G.adj i i else 0) =
      G.blockEdges b t u +
        ((if s = t then G.edgesToBlock b i u else 0) +
          (if s = u then G.edgesFromBlock b i t else 0) +
            if s = t ∧ s = u then G.adj i i else 0) := by
  rw [blockEdges_eq_add_sum_erase G (Function.update b i s) i, blockEdges_eq_add_sum_erase G b i,
    edgesToBlock_update, edgesFromBlock_update, Function.update_self,
    sum_congr rfl fun x hx => sum_congr rfl fun y hy => by
      rw [Function.update_of_ne (ne_of_mem_erase hx), Function.update_of_ne (ne_of_mem_erase hy)]]
  ring

/-- The number of edges inside the blocks when `i` moves to block `s`: the edges between `i` and the
other vertices of its block are lost, and those between `i` and the vertices of `s` gained. -/
theorem sum_blockEdges_self_update_add [Fintype β] (s : β) :
    ∑ t, G.blockEdges (Function.update b i s) t t +
        (G.edgesToBlock b i (b i) + G.edgesFromBlock b i (b i)) =
      ∑ t, G.blockEdges b t t + (G.edgesToBlock b i s + G.edgesFromBlock b i s) := by
  have h := sum_congr (s₁ := univ) rfl fun t _ => G.blockEdges_update_add b i s t t
  simp only [and_self, sum_add_distrib, sum_ite_eq, mem_univ, ite_true] at h
  omega

/-- The out-degree of block `t` when `i` moves to block `s`. -/
theorem blockOutDegree_update_add [Fintype β] (s t : β) :
    G.blockOutDegree (Function.update b i s) t + (if b i = t then G.outDegree i else 0) =
      G.blockOutDegree b t + if s = t then G.outDegree i else 0 := by
  rw [blockOutDegree_eq_sum, blockOutDegree_eq_sum]
  exact sum_filter_update_add b i s t G.outDegree

end Multigraph.Directed

end NetworkScience
