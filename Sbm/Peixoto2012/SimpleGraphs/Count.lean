module

public import Sbm.Peixoto2012.Defs
public import NetworkScience.ForMathlib.Combinatorics.ClassCount
public import Mathlib.Data.Sym.Card
public import Mathlib.Order.Sym2
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-! # Sec. III A: the number of simple graphs with given block counts

Eqs. (1)-(2), the count of simple graphs, and Eq. (8), the count of directed graphs: as printed,
with self-loops (`Ω_rr = C(n_r², e_rr)`), and without them, as the paper's simple graphs are.

An edge `{i, j}` lies in the class `s(b i, b j)` of unordered pairs of blocks, and a simple graph
has block counts `e` exactly when its edge set has `e_rs` edges in the class `s(r, s)` for `r ≠ s`
and `e_rr / 2` in the class `s(r, r)`. The edges of the different classes are chosen
independently, so the number of graphs is the product over the classes of the number of choices
in each (`Finset.card_powerset_filter_card_fiber_eq`), which is `Ω_rs` of Eq. (1). A directed
graph is a set of ordered pairs, sorted into the classes `(b i, b j)`. -/

@[expose] public section

namespace Peixoto2012

open Finset

variable {V β : Type*}

/-- The unordered pairs `{i, j}` of distinct vertices with `i` in block `r` and `j` in block `s`:
the places for an edge between `r` and `s` in a simple graph. -/
noncomputable def blockPairs [Fintype V] (b : V → β) (r s : β) : Finset (Sym2 V) := by
  classical exact {z | ¬ z.IsDiag ∧ ∃ i j, z = s(i, j) ∧ b i = r ∧ b j = s}

/-! ### Sums over the ordered pairs of an unordered pair -/

section Sym2Fiber

variable {α M : Type*} [Fintype α] [DecidableEq α] [AddCommMonoid M]

/-- The ordered pairs `p` with `s(p.1, p.2) = s(i, j)` are `(i, j)` and `(j, i)`: a sum over them
is `F (i, i)` on the diagonal and `F (i, j) + F (j, i)` off it. -/
theorem count_sum_sym2_fiber (F : α × α → M) (i j : α) :
    ∑ p with s(p.1, p.2) = s(i, j), F p = if i = j then F (i, i) else F (i, j) + F (j, i) := by
  have hfib : ({p | s(p.1, p.2) = s(i, j)} : Finset (α × α)) = {(i, j), (j, i)} := by
    ext ⟨a, c⟩
    simp
  rw [hfib]
  split_ifs with h
  · subst h
    simp
  · rw [sum_pair]
    intro hc
    exact h (Prod.ext_iff.1 hc).1

end Sym2Fiber

/-- Two subtypes have the same cardinality when maps in both directions, inverse to each other on
them, carry each onto the other. -/
theorem count_natCard_congr {X Y : Type*} {P : X → Prop} {Q : Y → Prop} (f : X → Y) (g : Y → X)
    (hf : ∀ x, P x → Q (f x)) (hg : ∀ y, Q y → P (g y)) (hgf : ∀ x, P x → g (f x) = x)
    (hfg : ∀ y, Q y → f (g y) = y) : Nat.card {x // P x} = Nat.card {y // Q y} :=
  Nat.card_congr
    { toFun := fun x => ⟨f x, hf x x.2⟩
      invFun := fun y => ⟨g y, hg y y.2⟩
      left_inv := fun x => Subtype.ext (hgf x x.2)
      right_inv := fun y => Subtype.ext (hfg y y.2) }

/-! ### The classes of unordered pairs of blocks -/

section Classes

variable [DecidableEq β]

/-- The number of edges that symmetric block counts `e` prescribe in the class `s(r, s)` of
unordered pairs of blocks: `e_rs` between two blocks, `e_rr / 2` inside a block. -/
def count_classTarget (e : β → β → ℕ) (he : ∀ r s, e r s = e s r) : Sym2 β → ℕ :=
  Sym2.lift ⟨fun r s => if r = s then e r s / 2 else e r s, fun r s => by
    by_cases h : r = s
    · subst h
      rfl
    · dsimp only
      rw [ite_eq_right h, ite_eq_right (Ne.symm h), he]⟩

theorem count_classTarget_mk (e : β → β → ℕ) (he : ∀ r s, e r s = e s r) (r s : β) :
    count_classTarget e he s(r, s) = if r = s then e r s / 2 else e r s :=
  rfl

/-- A count `C` of edges in each class of unordered pairs of blocks is the one prescribed by `e`
exactly when the block counts it gives, `C s(r, s)` between two blocks and `2 C s(r, r)` inside a
block, are `e`. -/
theorem count_forall_classTarget_iff {e : β → β → ℕ} (he : IsUndirectedBlockMatrix e)
    (C : Sym2 β → ℕ) :
    (∀ x, C x = count_classTarget e he.1 x) ↔
      ∀ r s, (if r = s then 2 else 1) * C s(r, s) = e r s := by
  constructor
  · intro h r s
    rw [h, count_classTarget_mk]
    by_cases hrs : r = s
    · subst hrs
      rw [ite_eq_left rfl, ite_eq_left rfl]
      exact Nat.mul_div_cancel' (even_iff_two_dvd.1 (he.2 r))
    · rw [ite_eq_right hrs, ite_eq_right hrs, one_mul]
  · intro h x
    induction x with
    | _ r s =>
      have hrs := h r s
      rw [count_classTarget_mk]
      by_cases h' : r = s
      · rw [ite_eq_left h'] at hrs ⊢
        omega
      · rw [ite_eq_right h'] at hrs ⊢
        omega

variable [Fintype β]

/-- A product over the unordered pairs of blocks is the product over the pairs `s < r` and over
the diagonal pairs: `∏_{r ≥ s}`. -/
theorem count_prod_sym2 [LinearOrder β] {M : Type*} [CommMonoid M] (h : Sym2 β → M) :
    ∏ x, h x = (∏ r, ∏ s with s < r, h s(r, s)) * ∏ r, h s(r, r) := by
  have hbij : ∏ x, h x = ∏ p ∈ ({p | p.2 ≤ p.1} : Finset (β × β)), h s(p.1, p.2) := by
    refine (prod_nbij' (fun p => s(p.1, p.2)) (fun x => (x.sup, x.inf)) ?_ ?_ ?_ ?_ ?_).symm
    · simp
    · intro x _
      induction x with
      | _ a c => simp
    · rintro ⟨a, c⟩ hp
      simp only [mem_filter, mem_univ, true_and] at hp
      simp [hp]
    · intro x _
      induction x with
      | _ a c =>
        rcases le_total a c with hac | hac
        · simp [hac, Sym2.eq_swap]
        · simp [hac]
    · intro _ _
      rfl
  rw [hbij, prod_filter, Fintype.prod_prod_type, ← prod_mul_distrib]
  refine prod_congr rfl fun r _ => ?_
  have hsplit : ∀ s, (if s ≤ r then h s(r, s) else 1) =
      (if s < r then h s(r, s) else 1) * (if s = r then h s(r, s) else 1) := by
    intro s
    rcases lt_trichotomy s r with hlt | heq | hgt
    · rw [ite_eq_left hlt.le, ite_eq_left hlt, ite_eq_right hlt.ne, mul_one]
    · subst heq
      rw [ite_eq_left le_rfl, ite_eq_right (lt_irrefl s), ite_eq_left rfl, one_mul]
    · rw [ite_eq_right (not_le.2 hgt), ite_eq_right (not_lt.2 hgt.le), ite_eq_right hgt.ne',
        one_mul]
  rw [prod_congr rfl fun s _ => hsplit s, prod_mul_distrib, prod_filter, prod_ite_eq']
  simp

end Classes

section Count

variable [Fintype V] [DecidableEq V] [Fintype β] [DecidableEq β]

omit [DecidableEq V] [Fintype β] in
/-- `n_r` is the number of vertices `i` with `b i = r`. -/
theorem count_blockSize_eq_card (b : V → β) (r : β) : blockSize b r = #{i | b i = r} := by
  rw [blockSize, Nat.card_eq_fintype_card, Fintype.card_subtype]

omit [DecidableEq V] [Fintype β] in
/-- `e_rs` as a sum over the ordered pairs of vertices. -/
theorem count_blockEdges_eq_sum (b : V → β) (A : V → V → ℕ) (r s : β) :
    blockEdges b A r s = ∑ p : V × V, if (b p.1, b p.2) = (r, s) then A p.1 p.2 else 0 := by
  simp only [blockEdges, Prod.mk.injEq]
  exact (Fintype.sum_prod_type' (fun i j => if b i = r ∧ b j = s then A i j else 0)).symm

omit [DecidableEq V] in
/-- `∑_rs e_rs = ∑_ij A_ij`: the block counts regroup the entries of the matrix. -/
theorem count_sum_blockEdges (b : V → β) (A : V → V → ℕ) :
    ∑ r, ∑ s, blockEdges b A r s = ∑ i, ∑ j, A i j := by
  simp_rw [count_blockEdges_eq_sum]
  rw [← Fintype.sum_prod_type' (fun r s => ∑ p : V × V,
      if (b p.1, b p.2) = (r, s) then A p.1 p.2 else 0), sum_comm]
  simp_rw [Prod.mk.eta, sum_ite_eq, mem_univ, ite_true]
  exact Fintype.sum_prod_type' (fun i j => A i j)

omit [Fintype β] in
/-- The block counts of a matrix given by a count `c` of the unordered pairs, an unordered pair
`{i, j}` with `i ≠ j` adding `c {i, j}` to `A i j` and to `A j i`, and a pair `{i, i}` adding
`2 c {i, i}` to `A i i`: the block counts are `c` summed over the class `s(r, s)`, twice inside a
block. -/
theorem count_blockEdges_sym2 (b : V → β) (c : Sym2 V → ℕ) (r s : β) :
    blockEdges b (fun i j => (if i = j then 2 else 1) * c s(i, j)) r s =
      (if r = s then 2 else 1) * ∑ z with Sym2.map b z = s(r, s), c z := by
  rw [count_blockEdges_eq_sum, ← sum_fiberwise univ (fun p : V × V => s(p.1, p.2)), sum_filter,
    mul_sum]
  refine sum_congr rfl fun z _ => ?_
  induction z with
  | _ i j =>
    rw [count_sum_sym2_fiber (fun p : V × V => if (b p.1, b p.2) = (r, s) then
      (if p.1 = p.2 then 2 else 1) * c s(p.1, p.2) else 0)]
    by_cases hij : i = j
    · subst hij
      rw [ite_eq_left rfl]
      dsimp only
      rw [ite_eq_left rfl, Sym2.map_mk]
      simp only [Prod.mk.injEq, Sym2.eq_iff]
      by_cases h1 : b i = r ∧ b i = s
      · rw [ite_eq_left h1, ite_eq_left (h1.1.symm.trans h1.2), ite_eq_left (Or.inl h1)]
      · have h2 : ¬ (b i = r ∧ b i = s ∨ b i = s ∧ b i = r) := by
          rintro (h | h)
          exacts [h1 h, h1 ⟨h.2, h.1⟩]
        rw [ite_eq_right h1, ite_eq_right h2, mul_zero]
    · rw [ite_eq_right hij]
      dsimp only
      rw [ite_eq_right hij, ite_eq_right (Ne.symm hij), Sym2.eq_swap (a := j), one_mul,
        Sym2.map_mk]
      simp only [Prod.mk.injEq, Sym2.eq_iff]
      by_cases hA : b i = r ∧ b j = s <;> by_cases hB : b j = r ∧ b i = s
      · rw [ite_eq_left hA, ite_eq_left hB, ite_eq_left (hA.1.symm.trans hB.2),
          ite_eq_left (Or.inl hA), two_mul]
      · have hrs : r ≠ s := fun h => hB ⟨hA.2.trans h.symm, hA.1.trans h⟩
        rw [ite_eq_left hA, ite_eq_right hB, ite_eq_right hrs, ite_eq_left (Or.inl hA), one_mul,
          add_zero]
      · have hrs : r ≠ s := fun h => hA ⟨hB.2.trans h.symm, hB.1.trans h⟩
        rw [ite_eq_right hA, ite_eq_left hB, ite_eq_right hrs, ite_eq_left (Or.inr ⟨hB.2, hB.1⟩),
          one_mul, zero_add]
      · have hC : ¬ (b i = r ∧ b j = s ∨ b i = s ∧ b j = r) := by
          rintro (h | h)
          exacts [hA h, hB ⟨h.2, h.1⟩]
        rw [ite_eq_right hA, ite_eq_right hB, ite_eq_right hC, mul_zero, add_zero]

omit [Fintype β] in
/-- The block counts of the matrix of a set `F` of unordered pairs (a pair `{i, j}` with `i ≠ j`
adding `1` to `A i j` and to `A j i`, a pair `{i, i}` adding `2` to `A i i`): the number of pairs
of `F` in the class `s(r, s)`, twice inside a block. -/
theorem count_blockEdges_indicator (b : V → β) (F : Finset (Sym2 V)) (r s : β) :
    blockEdges b (fun i j => (if i = j then 2 else 1) * if s(i, j) ∈ F then 1 else 0) r s =
      (if r = s then 2 else 1) * #{z ∈ F | Sym2.map b z = s(r, s)} := by
  rw [count_blockEdges_sym2 b (fun z => if z ∈ F then 1 else 0), ← sum_filter,
    ← card_eq_sum_ones, filter_filter]
  congr 2
  ext z
  simp [and_comm]

omit [DecidableEq V] [Fintype β] [DecidableEq β] in
/-- The unordered pairs `{i, j}`, `i ≠ j`, of the class `s(r, s)` are the places `blockPairs b r s`
for an edge between `r` and `s`. -/
theorem count_mem_blockPairs (b : V → β) (r s : β) (z : Sym2 V) :
    z ∈ blockPairs b r s ↔ ¬ z.IsDiag ∧ Sym2.map b z = s(r, s) := by
  classical
  simp only [blockPairs, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨hd, i, j, rfl, hi, hj⟩
    exact ⟨hd, by rw [Sym2.map_mk, hi, hj]⟩
  · rintro ⟨hd, hm⟩
    refine ⟨hd, ?_⟩
    induction z with
    | _ i j =>
      rw [Sym2.map_mk, Sym2.eq_iff] at hm
      rcases hm with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨i, j, rfl, h1, h2⟩
      · exact ⟨j, i, Sym2.eq_swap, h2, h1⟩

omit [Fintype β] in
theorem count_filter_not_isDiag_eq_blockPairs (b : V → β) (r s : β) :
    ({z ∈ ({z | ¬ z.IsDiag} : Finset (Sym2 V)) | Sym2.map b z = s(r, s)} : Finset (Sym2 V)) =
      blockPairs b r s := by
  ext z
  rw [count_mem_blockPairs]
  simp

omit [Fintype β] in
/-- Between two blocks `r ≠ s` there are `n_r n_s` places for an edge. -/
theorem count_card_blockPairs (b : V → β) {r s : β} (hrs : r ≠ s) :
    #(blockPairs b r s) = blockSize b r * blockSize b s := by
  have himage : blockPairs b r s =
      (({i | b i = r} : Finset V) ×ˢ ({j | b j = s} : Finset V)).image
        (fun p : V × V => s(p.1, p.2)) := by
    ext z
    rw [count_mem_blockPairs]
    simp only [mem_image, mem_product, mem_filter, mem_univ, true_and, Prod.exists]
    constructor
    · rintro ⟨hd, hm⟩
      induction z with
      | _ i j =>
        rw [Sym2.map_mk, Sym2.eq_iff] at hm
        rcases hm with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact ⟨i, j, ⟨h1, h2⟩, rfl⟩
        · exact ⟨j, i, ⟨h2, h1⟩, Sym2.eq_swap⟩
    · rintro ⟨i, j, ⟨hi, hj⟩, rfl⟩
      refine ⟨?_, by rw [Sym2.map_mk, hi, hj]⟩
      rw [Sym2.mk_isDiag_iff]
      rintro rfl
      exact hrs (hi.symm.trans hj)
  rw [himage, card_image_of_injOn, card_product, count_blockSize_eq_card,
    count_blockSize_eq_card]
  rintro ⟨i, j⟩ hp ⟨i', j'⟩ hp' heq
  simp only [coe_product, coe_filter, mem_univ, true_and, Set.mem_prod,
    Set.mem_ofPred_eq] at hp hp'
  simp only [Sym2.eq_iff] at heq
  rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · exact absurd (hp.1.symm.trans hp'.2) hrs

omit [Fintype β] in
/-- Inside block `r` there are `C(n_r, 2)` places for an edge. -/
theorem count_card_blockPairs_diag (b : V → β) (r : β) :
    #(blockPairs b r r) = (blockSize b r).choose 2 := by
  have himage : blockPairs b r r =
      ({i | b i = r} : Finset V).offDiag.image Sym2.mk.uncurry := by
    ext z
    rw [count_mem_blockPairs]
    simp only [mem_image, mem_offDiag, mem_filter, mem_univ, true_and, Prod.exists,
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
  rw [himage, Sym2.card_image_offDiag, count_blockSize_eq_card]

set_option linter.unusedSectionVars false in
/-- **Eq. (1)** (`eq:simle_edges`), between two blocks: the edges between blocks `r ≠ s` can be
chosen in `Ω_rs = C(n_r n_s, m)` ways when there are `m` of them. -/
theorem equation1 (b : V → β) {r s : β} (hrs : r ≠ s) (m : ℕ) :
    #((blockPairs b r s).powersetCard m) = (blockSize b r * blockSize b s).choose m := by
  rw [card_powersetCard, count_card_blockPairs b hrs]

set_option linter.unusedSectionVars false in
/-- **Eq. (1)** (`eq:simle_edges`), inside a block: the `m = e_rr / 2` edges inside block `r` can
be chosen in `Ω_rr = C(C(n_r, 2), m)` ways. -/
theorem equation1_diag (b : V → β) (r : β) (m : ℕ) :
    #((blockPairs b r r).powersetCard m) = ((blockSize b r).choose 2).choose m := by
  rw [card_powersetCard, count_card_blockPairs_diag]

omit [Fintype V] in
/-- The adjacency matrix of the simple graph with edge set `F` (unordered pairs of distinct
vertices). -/
theorem count_simpleAdj_fromEdgeSet (F : Finset (Sym2 V)) (hF : ∀ z ∈ F, ¬ z.IsDiag) :
    simpleAdj (SimpleGraph.fromEdgeSet (F : Set (Sym2 V))) =
      fun i j => (if i = j then 2 else 1) * if s(i, j) ∈ F then 1 else 0 := by
  funext i j
  by_cases hij : i = j
  · subst hij
    have hi : s(i, i) ∉ F := fun h => hF _ h (Sym2.mk_isDiag_iff.2 rfl)
    simp [simpleAdj, hi]
  · simp [simpleAdj, SimpleGraph.fromEdgeSet_adj, hij]

/-- The simple graphs with block counts `e` are counted class by class: `C(N_x, k_x)` choices of
the `k_x` edges of the class `x` of unordered pairs of blocks among its `N_x` places. -/
theorem count_simpleCount_eq_prod (b : V → β) {e : β → β → ℕ} (he : IsUndirectedBlockMatrix e) :
    simpleCount b e = ∏ x, (#{z ∈ ({z | ¬ z.IsDiag} : Finset (Sym2 V)) |
      Sym2.map b z = x}).choose (count_classTarget e he.1 x) := by
  classical
  set U : Finset (Sym2 V) := {z | ¬ z.IsDiag} with hU
  have hUdiag : ∀ F ∈ U.powerset, ∀ z ∈ F, ¬ z.IsDiag := fun F hF z hz => by
    have := mem_powerset.1 hF hz
    simpa [hU] using this
  rw [← card_powerset_filter_card_fiber_eq U (Sym2.map b) (count_classTarget e he.1),
    ← Nat.card_eq_finsetCard, simpleCount]
  have hgf : ∀ G : SimpleGraph V,
      SimpleGraph.fromEdgeSet ((({z ∈ U | z ∈ G.edgeSet} : Finset (Sym2 V))) : Set (Sym2 V)) =
        G := by
    intro G
    ext i j
    simp only [SimpleGraph.fromEdgeSet_adj, coe_filter, Set.mem_ofPred_eq, hU, mem_filter,
      mem_univ, true_and, Sym2.mk_isDiag_iff, SimpleGraph.mem_edgeSet]
    exact ⟨fun h => h.1.2, fun h => ⟨⟨G.ne_of_adj h, h⟩, G.ne_of_adj h⟩⟩
  refine count_natCard_congr (fun G => {z ∈ U | z ∈ G.edgeSet})
    (fun F => SimpleGraph.fromEdgeSet (F : Set (Sym2 V))) ?_ ?_ (fun G _ => hgf G) ?_
  · intro G hG
    rw [mem_filter, mem_powerset]
    refine ⟨filter_subset _ _, (count_forall_classTarget_iff he _).2 fun r s => ?_⟩
    rw [← count_blockEdges_indicator, ← count_simpleAdj_fromEdgeSet _ (hUdiag _
      (mem_powerset.2 (filter_subset _ _))), hgf]
    exact hG r s
  · intro F hF
    rw [mem_filter] at hF
    intro r s
    rw [count_simpleAdj_fromEdgeSet F (hUdiag F hF.1), count_blockEdges_indicator]
    exact (count_forall_classTarget_iff he _).1 hF.2 r s
  · intro F hF
    rw [mem_filter] at hF
    ext z
    simp only [mem_filter, SimpleGraph.edgeSet_fromEdgeSet, Set.mem_sdiff, mem_coe,
      Sym2.mem_diagSet]
    constructor
    · exact fun h => h.2.1
    · exact fun h => ⟨mem_powerset.1 hF.1 h, h, hUdiag F hF.1 z h⟩

/-- **Eq. (2)** (`eq:omega_prod`): the number of simple graphs with block counts `e` is
`Ω = ∏_{r ≥ s} Ω_rs`. -/
theorem equation2 [LinearOrder β] (b : V → β) {e : β → β → ℕ} (he : IsUndirectedBlockMatrix e) :
    simpleCount b e =
      (∏ r, ∏ s with s < r, (blockSize b r * blockSize b s).choose (e r s)) *
        ∏ r, ((blockSize b r).choose 2).choose (e r r / 2) := by
  rw [count_simpleCount_eq_prod b he, count_prod_sym2]
  congr 1
  · refine prod_congr rfl fun r _ => prod_congr rfl fun s hs => ?_
    have hsr : s < r := (mem_filter.1 hs).2
    rw [count_classTarget_mk, ite_eq_right hsr.ne', count_filter_not_isDiag_eq_blockPairs,
      ← card_powersetCard, equation1 b hsr.ne']
  · refine prod_congr rfl fun r _ => ?_
    rw [count_classTarget_mk, ite_eq_left rfl, count_filter_not_isDiag_eq_blockPairs,
      ← card_powersetCard, equation1_diag]

omit [Fintype β] in
/-- The block counts of the matrix of a set `F` of ordered pairs (`A i j = 1` when `(i, j) ∈ F`):
the number of pairs of `F` in the class `(r, s)`. -/
theorem count_blockEdges_digraph (b : V → β) (F : Finset (V × V)) (r s : β) :
    blockEdges b (fun i j => if (i, j) ∈ F then 1 else 0) r s =
      #{p ∈ F | (b p.1, b p.2) = (r, s)} := by
  have hF : ∑ p ∈ F, (if (b p.1, b p.2) = (r, s) then 1 else 0) =
      ∑ p, if p ∈ F then (if (b p.1, b p.2) = (r, s) then 1 else 0) else 0 := by
    rw [sum_ite_mem, univ_inter]
  rw [count_blockEdges_eq_sum, card_filter, hF]
  refine sum_congr rfl fun p _ => ?_
  split_ifs <;> simp_all

omit [DecidableEq V] [Fintype β] in
/-- The ordered pairs `(i, j)` with `i` in block `r` and `j` in block `s` number `n_r n_s`. -/
theorem count_card_filter_prod (b : V → β) (r s : β) :
    #({p | (b p.1, b p.2) = (r, s)} : Finset (V × V)) = blockSize b r * blockSize b s := by
  rw [count_blockSize_eq_card, count_blockSize_eq_card, ← card_product]
  congr 1
  ext p
  simp

/-- The directed graphs with block counts `e` are counted class by class, the class of an ordered
pair `(i, j)` being `(b i, b j)`: `C(N_x, e_x)` choices of the edges of the class `x` among its
`N_x` places in `U`. -/
theorem count_digraph_eq_prod (b : V → β) (e : β → β → ℕ) (U : Finset (V × V)) :
    Nat.card {G : Digraph V // (∀ i j, G.Adj i j → (i, j) ∈ U) ∧
        ∀ r s, blockEdges b (digraphAdj G) r s = e r s} =
      ∏ x : β × β, (#{p ∈ U | (b p.1, b p.2) = x}).choose (e x.1 x.2) := by
  classical
  rw [← card_powerset_filter_card_fiber_eq U (fun p : V × V => (b p.1, b p.2))
    (fun x => e x.1 x.2), ← Nat.card_eq_finsetCard]
  have hadj : ∀ G : Digraph V,
      digraphAdj G =
        fun i j => if (i, j) ∈ ({p | G.Adj p.1 p.2} : Finset (V × V)) then 1 else 0 := by
    intro G
    funext i j
    simp [digraphAdj]
  refine count_natCard_congr (fun G : Digraph V => ({p | G.Adj p.1 p.2} : Finset (V × V)))
    (fun F => ⟨fun i j => (i, j) ∈ F⟩) ?_ ?_ ?_ ?_
  · rintro G ⟨hU, hG⟩
    rw [mem_filter, mem_powerset]
    refine ⟨fun p hp => ?_, fun x => ?_⟩
    · rw [mem_filter] at hp
      exact hU p.1 p.2 hp.2
    · rw [← hG x.1 x.2, hadj, count_blockEdges_digraph]
  · intro F hF
    rw [mem_filter, mem_powerset] at hF
    refine ⟨fun i j h => hF.1 h, fun r s => ?_⟩
    have : digraphAdj (⟨fun i j => (i, j) ∈ F⟩ : Digraph V) =
        fun i j => if (i, j) ∈ F then 1 else 0 := by
      funext i j
      simp [digraphAdj]
    rw [this, count_blockEdges_digraph]
    exact hF.2 (r, s)
  · intro G _
    ext i j
    simp
  · intro F _
    ext p
    simp

/-- **Eq. (8)** (`eq:omega_dir`), as printed: the number of directed graphs with block counts
`e`, at most one edge from each vertex to each vertex and self-loops allowed, is
`∏_rs C(n_r n_s, e_rs)`. -/
theorem equation8 (b : V → β) (e : β → β → ℕ) :
    digraphCount b e = ∏ r, ∏ s, (blockSize b r * blockSize b s).choose (e r s) := by
  have h := count_digraph_eq_prod b e univ
  simp only [mem_univ, implies_true, true_and] at h
  rw [digraphCount, h, Fintype.prod_prod_type]
  refine prod_congr rfl fun r _ => prod_congr rfl fun s _ => ?_
  rw [count_card_filter_prod]

/-- **Eq. (8)** (`eq:omega_dir`), for the paper's simple graphs (no self-loops): the diagonal
factors are `C(n_r (n_r - 1), e_rr)`. Correction of the printed `Ω_rr = C(n_r², e_rr)`, which
counts self-loops. -/
theorem equation8_loopless (b : V → β) (e : β → β → ℕ) :
    looplessDigraphCount b e =
      (∏ r, ∏ s with s ≠ r, (blockSize b r * blockSize b s).choose (e r s)) *
        ∏ r, (blockSize b r * (blockSize b r - 1)).choose (e r r) := by
  have h := count_digraph_eq_prod b e (univ.filter fun p : V × V => p.1 ≠ p.2)
  have hP : ∀ G : Digraph V,
      ((∀ i j, G.Adj i j → (i, j) ∈ (univ.filter fun p : V × V => p.1 ≠ p.2)) ∧
        ∀ r s, blockEdges b (digraphAdj G) r s = e r s) ↔
        ((∀ i, ¬ G.Adj i i) ∧ ∀ r s, blockEdges b (digraphAdj G) r s = e r s) := by
    intro G
    simp only [mem_filter, mem_univ, true_and]
    refine and_congr_left' ⟨fun h i hi => h i i hi rfl, fun h i j hij hc => ?_⟩
    subst hc
    exact h i hij
  rw [looplessDigraphCount, ← Nat.card_congr (Equiv.subtypeEquivRight hP), h,
    Fintype.prod_prod_type, ← prod_mul_distrib]
  refine prod_congr rfl fun r _ => ?_
  rw [← prod_erase_mul _ _ (mem_univ r), filter_ne']
  congr 1
  · refine prod_congr rfl fun s hs => ?_
    have hsr : s ≠ r := ne_of_mem_erase hs
    rw [← count_card_filter_prod]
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
    rw [this, offDiag_card, count_blockSize_eq_card, Nat.mul_sub_one]

set_option linter.unusedSectionVars false in
/-- The block counts of a simple graph add up to twice its number of edges (`∑_rs e_rs = 2E`). -/
theorem sum_blockEdges_simpleAdj (b : V → β) (G : SimpleGraph V) :
    ∑ r, ∑ s, blockEdges b (simpleAdj G) r s = 2 * Nat.card G.edgeSet := by
  classical
  rw [count_sum_blockEdges, Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card,
    ← SimpleGraph.sum_degrees_eq_twice_card_edges]
  refine sum_congr rfl fun i _ => ?_
  rw [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter,
    card_filter]
  simp [simpleAdj]

end Count

end Peixoto2012
