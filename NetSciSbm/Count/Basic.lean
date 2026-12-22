module

public import NetworkScience.Multigraph.Blocks
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Sym.Card

/-! # Counting graphs with given block counts: the classes of pairs of blocks

To count the graphs with given block counts, Peixoto (2012) sorts the unordered pairs of vertices
`{i, j}` into the classes `s(b i, b j)` of unordered pairs of blocks, and chooses the edges of each
class independently of the others.

* `blockPairEdges e`: the number of edges that symmetric block counts `e` put in the class
  `s(r, s)`: `e_rs` between two blocks, `e_rr / 2` inside a block.
* `Multigraph.blockEdges_eq_iff`: a multigraph has the block counts `e` exactly when the
  multiplicities of the unordered pairs of each class add up to `blockPairEdges e`.
* `card_sym2_map_eq_of_ne`, `card_sym2_map_eq_self`, `card_not_isDiag_sym2_map_eq_self`: the
  unordered pairs of vertices of a class number `n_r n_s` between two blocks, `((n_r, 2))` inside a
  block, and `C(n_r, 2)` inside a block without the pairs `{i, i}`.

T. P. Peixoto, *Entropy of stochastic blockmodel ensembles*, Physical Review E 85, 056122 (2012). -/

@[expose] public section

open Finset

namespace NetworkScience

variable {V β : Type*}

section BlockPairEdges

variable [DecidableEq β]

/-- The number of edges that symmetric block counts `e` put in the class `s(r, s)` of unordered
pairs of blocks: `e_rs` between two blocks, `e_rr / 2` inside a block. -/
def blockPairEdges (e : β → β → ℕ) (he : ∀ r s, e r s = e s r) : Sym2 β → ℕ :=
  Sym2.lift ⟨fun r s => if r = s then e r s / 2 else e r s, fun r s => by
    by_cases h : r = s
    · subst h
      rfl
    · dsimp only
      rw [ite_eq_right h, ite_eq_right (Ne.symm h), he]⟩

@[simp]
theorem blockPairEdges_mk (e : β → β → ℕ) (he : ∀ r s, e r s = e s r) (r s : β) :
    blockPairEdges e he s(r, s) = if r = s then e r s / 2 else e r s :=
  rfl

end BlockPairEdges

namespace Multigraph

variable [DecidableEq V] [Fintype V] [DecidableEq β]

/-- A multigraph has the block counts `e`, symmetric with an even diagonal, exactly when the
multiplicities of the unordered pairs of vertices of each class `s(r, s)` add up to
`blockPairEdges e s(r, s)`. -/
theorem blockEdges_eq_iff (G : Multigraph V) (b : V → β) {e : β → β → ℕ}
    (hsymm : ∀ r s, e r s = e s r) (heven : ∀ r, Even (e r r)) :
    (∀ r s, G.blockEdges b r s = e r s) ↔
      ∀ x : Sym2 β, ∑ z with z.map b = x, G.mult z = blockPairEdges e hsymm x := by
  constructor
  · intro h x
    induction x with
    | _ r s =>
      rw [blockPairEdges_mk]
      by_cases hrs : r = s
      · subst hrs
        rw [ite_eq_left rfl, ← h r r, blockEdges_self, Nat.mul_div_cancel_left _ two_pos]
      · rw [ite_eq_right hrs, ← h r s, blockEdges_of_ne _ _ hrs]
  · intro h r s
    by_cases hrs : r = s
    · subst hrs
      rw [blockEdges_self, h, blockPairEdges_mk, ite_eq_left rfl]
      exact Nat.mul_div_cancel' (even_iff_two_dvd.1 (heven r))
    · rw [blockEdges_of_ne _ _ hrs, h, blockPairEdges_mk, ite_eq_right hrs]

end Multigraph

section Card

variable [Fintype V] [DecidableEq V] [DecidableEq β]

omit [Fintype V] [DecidableEq V] [DecidableEq β] in
/-- Between two blocks `r ≠ s` an unordered pair of vertices is never a pair `{i, i}`. -/
theorem not_isDiag_of_sym2_map_eq (b : V → β) {r s : β} (hrs : r ≠ s) {z : Sym2 V}
    (hz : z.map b = s(r, s)) : ¬ z.IsDiag := by
  induction z with
  | _ i j =>
    rintro hd
    rw [Sym2.mk_isDiag_iff] at hd
    subst hd
    rw [Sym2.map_mk, Sym2.eq_iff] at hz
    rcases hz with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact hrs (h1.symm.trans h2)
    · exact hrs (h2.symm.trans h1)

/-- Between two blocks `r ≠ s` the unordered pairs of vertices number `n_r n_s`. -/
theorem card_sym2_map_eq_of_ne (b : V → β) {r s : β} (hrs : r ≠ s) :
    #{z : Sym2 V | z.map b = s(r, s)} = blockSize b r * blockSize b s := by
  have himage : ({z : Sym2 V | z.map b = s(r, s)} : Finset (Sym2 V)) =
      (({i | b i = r} : Finset V) ×ˢ ({j | b j = s} : Finset V)).image
        (fun p : V × V => s(p.1, p.2)) := by
    ext z
    simp only [mem_filter, mem_univ, true_and, mem_image, mem_product, Prod.exists]
    constructor
    · intro hm
      induction z with
      | _ i j =>
        rw [Sym2.map_mk, Sym2.eq_iff] at hm
        rcases hm with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact ⟨i, j, ⟨h1, h2⟩, rfl⟩
        · exact ⟨j, i, ⟨h2, h1⟩, Sym2.eq_swap⟩
    · rintro ⟨i, j, ⟨hi, hj⟩, rfl⟩
      rw [Sym2.map_mk, hi, hj]
  rw [himage, card_image_of_injOn, card_product, blockSize, blockSize]
  rintro ⟨i, j⟩ hp ⟨i', j'⟩ hp' heq
  simp only [coe_product, coe_filter, mem_univ, true_and, Set.mem_prod,
    Set.mem_ofPred_eq] at hp hp'
  simp only [Sym2.eq_iff] at heq
  rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · exact absurd (hp.1.symm.trans hp'.2) hrs

/-- Between two blocks `r ≠ s` the unordered pairs of distinct vertices number `n_r n_s`. -/
theorem card_not_isDiag_sym2_map_eq_of_ne (b : V → β) {r s : β} (hrs : r ≠ s) :
    #{z : Sym2 V | ¬ z.IsDiag ∧ z.map b = s(r, s)} = blockSize b r * blockSize b s := by
  rw [← card_sym2_map_eq_of_ne b hrs]
  congr 1
  ext z
  simp only [mem_filter, mem_univ, true_and, and_iff_right_iff_imp]
  exact not_isDiag_of_sym2_map_eq b hrs

omit [DecidableEq V] in
/-- Inside block `r` the unordered pairs of vertices, the pairs `{i, i}` included, number
`((n_r, 2)) = n_r (n_r + 1) / 2`. -/
theorem card_sym2_map_eq_self (b : V → β) (r : β) :
    #{z : Sym2 V | z.map b = s(r, r)} = (blockSize b r).multichoose 2 := by
  have hsym : ({z : Sym2 V | z.map b = s(r, r)} : Finset (Sym2 V)) =
      ({i | b i = r} : Finset V).sym2 := by
    ext z
    rw [mem_sym2_iff]
    induction z with
    | _ i j =>
      simp only [mem_filter, mem_univ, true_and, Sym2.map_mk, Sym2.eq_iff, Sym2.mem_iff]
      constructor
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) a (rfl | rfl) <;> assumption
      · intro h
        exact Or.inl ⟨h i (Or.inl rfl), h j (Or.inr rfl)⟩
  rw [hsym, card_sym2, blockSize, Nat.multichoose_eq, show #{i | b i = r} + 2 - 1 =
    #{i | b i = r} + 1 by omega]

/-- Inside block `r` the unordered pairs of distinct vertices number `C(n_r, 2)`. -/
theorem card_not_isDiag_sym2_map_eq_self (b : V → β) (r : β) :
    #{z : Sym2 V | ¬ z.IsDiag ∧ z.map b = s(r, r)} = (blockSize b r).choose 2 := by
  have himage : ({z : Sym2 V | ¬ z.IsDiag ∧ z.map b = s(r, r)} : Finset (Sym2 V)) =
      ({i | b i = r} : Finset V).offDiag.image Sym2.mk.uncurry := by
    ext z
    simp only [mem_filter, mem_univ, true_and, mem_image, mem_offDiag, Prod.exists,
      Function.uncurry_apply_pair]
    constructor
    · rintro ⟨hd, hm⟩
      induction z with
      | _ i j =>
        rw [Sym2.map_mk, Sym2.eq_iff] at hm
        rw [Sym2.mk_isDiag_iff] at hd
        exact ⟨i, j, ⟨hm.elim (·.1) (·.1), hm.elim (·.2) (·.2), hd⟩, rfl⟩
    · rintro ⟨i, j, ⟨hi, hj, hij⟩, rfl⟩
      exact ⟨Sym2.mk_isDiag_iff.not.2 hij, by rw [Sym2.map_mk, hi, hj]⟩
  rw [himage, Sym2.card_image_offDiag, blockSize]

end Card

end NetworkScience
