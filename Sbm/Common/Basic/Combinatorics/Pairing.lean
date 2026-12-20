module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Data.Nat.Factorial.DoubleFactorial
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.GroupTheory.Perm.Centralizer
public import Mathlib.GroupTheory.Perm.DomMulAct
public import Mathlib.SetTheory.Cardinal.Finite

/-! # Pairings of a finite set, counted by the classes of their pairs

A pairing of a finite set `S` is an involution of `S` with no fixed point: it splits `S` into
pairs `{s, σ s}`. For a map `c : S → C` sorting the elements into classes, the class-pair count
`classPairCount c σ x y` is the number of elements of class `x` paired with an element of class
`y`; it is symmetric, its diagonal entries are even (twice the number of pairs inside a class),
and its rows add up to the class sizes.

* `card_isPairing`: a set of even size `n` has `(n - 1)!!` pairings.
* `card_isPairing_classPairCount`: the pairings with class-pair counts `M` number
  `∏_x (d_x! / ∏_y M_xy!) ∏_{x < y} M_xy! ∏_x (M_xx - 1)!!`, `d_x` the size of class `x`: the
  elements of each class are assigned to the classes of their partners, then paired, class pair by
  class pair.
* `card_isPairing_classPairCount_mul`: the same, multiplied out,
  `#{σ} · ∏_{x < y} M_xy! · ∏_x M_xx!! = ∏_x d_x!`.
* `classPairCount_comp`: coarsening the classes adds up the counts.

With `S` the half-edges of a graph, `c` the vertex of each half-edge, a pairing is a configuration
of the configuration model and `classPairCount` its multigraph (`M_ii` twice the self-loops);
with `c` the block of the vertex, it is the matrix of block counts. -/

@[expose] public section

open Finset

namespace Equiv.Perm

variable {S C D : Type*} [Fintype S] [DecidableEq S]

/-- A pairing: an involution with no fixed point. -/
def IsPairing (σ : Perm S) : Prop := σ * σ = 1 ∧ ∀ s, σ s ≠ s

/-- The number of elements of class `x` paired with an element of class `y`. -/
def classPairCount [DecidableEq C] (c : S → C) (σ : Perm S) (x y : C) : ℕ :=
  #{s | c s = x ∧ c (σ s) = y}

omit [Fintype S] [DecidableEq S] in
/-- A pairing, element by element: each element is the partner of its partner, and differs from
it. -/
private theorem isPairing_iff_forall {σ : Perm S} :
    IsPairing σ ↔ ∀ s, σ (σ s) = s ∧ σ s ≠ s := by
  simp only [IsPairing, Perm.ext_iff, Perm.mul_apply, Perm.one_apply, forall_and]

omit [Fintype S] [DecidableEq S] in
private theorem pairing_apply_apply {σ : Perm S} (hσ : IsPairing σ) (s : S) : σ (σ s) = s :=
  (isPairing_iff_forall.1 hσ s).1

omit [DecidableEq S] in
/-- Counting the elements with property `P` by the value of `f`. -/
private theorem pairing_card_fiberwise [DecidableEq C] (P : S → Prop) [DecidablePred P]
    (f : S → C) (t : Finset C) (H : ∀ s, P s → f s ∈ t) :
    #{s | P s} = ∑ u ∈ t, #{s | P s ∧ f s = u} := by
  rw [card_eq_sum_card_fiberwise (f := f) (t := t) (fun s hs => H s (by simpa using hs))]
  simp only [filter_filter]

section ClassPairs

variable [DecidableEq C] (c : S → C) {σ : Perm S}

omit [DecidableEq S] in
theorem classPairCount_symm (hσ : IsPairing σ) (x y : C) :
    classPairCount c σ x y = classPairCount c σ y x := by
  unfold classPairCount
  refine card_nbij' σ σ ?_ ?_ ?_ ?_ <;> intro s hs
  · simp only [mem_coe, mem_filter, mem_univ, true_and, pairing_apply_apply hσ] at hs ⊢
    exact ⟨hs.2, hs.1⟩
  · simp only [mem_coe, mem_filter, mem_univ, true_and, pairing_apply_apply hσ] at hs ⊢
    exact ⟨hs.2, hs.1⟩
  · exact pairing_apply_apply hσ s
  · exact pairing_apply_apply hσ s

theorem even_classPairCount_self (hσ : IsPairing σ) (x : C) : Even (classPairCount c σ x x) := by
  have hinv : ∀ s, (c (σ s) = x ∧ c (σ (σ s)) = x) ↔ (c s = x ∧ c (σ s) = x) := by
    intro s
    rw [pairing_apply_apply hσ]
    exact And.comm
  set π := σ.subtypePerm (p := fun s => c s = x ∧ c (σ s) = x) hinv
  have h2 : π ^ 2 = 1 := by
    ext ⟨s, hs⟩
    simp [π, sq, pairing_apply_apply hσ]
  have hsupp : π.support = univ := by
    ext ⟨s, hs⟩
    simp [π, Perm.mem_support, hσ.2 s]
  have h := Perm.two_dvd_card_support h2
  rw [hsupp, card_univ, Fintype.card_subtype] at h
  exact even_iff_two_dvd.2 h

omit [DecidableEq S] in
theorem sum_classPairCount [Fintype C] (σ : Perm S) (x : C) :
    ∑ y, classPairCount c σ x y = #{s | c s = x} := by
  rw [pairing_card_fiberwise _ (fun s => c (σ s)) univ (fun _ _ => mem_univ _)]
  rfl

omit [DecidableEq S] in
theorem classPairCount_comp [Fintype C] [DecidableEq D] (g : C → D) (σ : Perm S) (x y : D) :
    classPairCount (g ∘ c) σ x y = ∑ u with g u = x, ∑ w with g w = y, classPairCount c σ u w := by
  unfold classPairCount
  rw [pairing_card_fiberwise _ c {u | g u = x} (fun s hs => by simpa using hs.1)]
  refine sum_congr rfl fun u hu => ?_
  rw [pairing_card_fiberwise _ (fun s => c (σ s)) {w | g w = y}
    (fun s hs => by simpa using hs.1.2)]
  refine sum_congr rfl fun w hw => ?_
  simp only [mem_filter, mem_univ, true_and] at hu hw
  congr 1
  ext s
  simp only [mem_filter, mem_univ, true_and, Function.comp_apply]
  constructor
  · rintro ⟨⟨-, rfl⟩, rfl⟩
    exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨⟨⟨hu, hw⟩, rfl⟩, rfl⟩

/-- `n! = (n - 1)!! n!!`, with `(0 - 1)!! = 0!! = 1` in `ℕ`. -/
private theorem pairing_factorial_eq (n : ℕ) :
    n.factorial = (n - 1).doubleFactorial * n.doubleFactorial := by
  cases n with
  | zero => rfl
  | succ n => rw [Nat.factorial_eq_mul_doubleFactorial, Nat.add_sub_cancel, mul_comm]

/-- A pairing of a set of size `2k` is a product of `k` disjoint transpositions. -/
private theorem isPairing_iff_cycleType {k : ℕ} (hk : Fintype.card S = k + k) (σ : Perm S) :
    IsPairing σ ↔ σ.cycleType = Multiset.replicate k 2 := by
  constructor
  · intro hσ
    have h2 : σ ^ 2 = 1 := by rw [sq]; exact hσ.1
    have hall : ∀ a ∈ σ.cycleType, a = 2 := fun a ha =>
      le_antisymm (Nat.le_of_dvd two_pos
        ((Perm.dvd_of_mem_cycleType ha).trans (orderOf_dvd_of_pow_eq_one h2)))
        (Perm.two_le_of_mem_cycleType ha)
    have hrep := Multiset.eq_replicate_card.2 hall
    have hsupp : σ.support = univ := by
      ext s
      simp [Perm.mem_support, hσ.2 s]
    have hsum := σ.sum_cycleType
    rw [hsupp, card_univ, hk, hrep, Multiset.sum_replicate, smul_eq_mul] at hsum
    rw [hrep]
    congr 1
    omega
  · intro hσ
    have h2 : σ ^ 2 = 1 := by
      rw [← orderOf_dvd_iff_pow_eq_one, ← Perm.lcm_cycleType, hσ, Multiset.lcm_dvd]
      intro b hb
      rw [Multiset.eq_of_mem_replicate hb]
    have hsupp : σ.support = univ := by
      apply eq_univ_of_card
      rw [← Perm.sum_cycleType, hσ, Multiset.sum_replicate, smul_eq_mul, hk]
      ring
    refine ⟨by rw [← sq]; exact h2, fun s => ?_⟩
    have hs : s ∈ σ.support := hsupp ▸ mem_univ s
    exact Perm.mem_support.1 hs

/-- A set of even size `n` has `(n - 1)!!` pairings.

Proof: for `n = 2k`, the pairings are the permutations of cycle type `(2, …, 2)` (`k` times),
which number `n! / (2^k k!)` (`Equiv.Perm.card_of_cycleType_mul_eq`), and
`n! = (n - 1)!! n!!` with `n!! = 2^k k!`. -/
theorem card_isPairing (h : Even (Fintype.card S)) :
    Nat.card {σ : Perm S // IsPairing σ} = (Fintype.card S - 1).doubleFactorial := by
  classical
  obtain ⟨k, hk⟩ := h
  have hcard : Nat.card {σ : Perm S // IsPairing σ} =
      #({g | g.cycleType = Multiset.replicate k 2} : Finset (Perm S)) := by
    rw [Nat.card_eq_fintype_card, ← Fintype.card_subtype]
    exact Fintype.card_congr (Equiv.subtypeEquivRight (isPairing_iff_cycleType hk))
  have hmul := Perm.card_of_cycleType_mul_eq S (Multiset.replicate k 2)
  rw [ite_eq_left (⟨by rw [Multiset.sum_replicate, smul_eq_mul, hk]; omega,
    fun a ha => (Multiset.eq_of_mem_replicate ha).ge⟩ : _ ∧ _)] at hmul
  have hprod : ∏ n ∈ (Multiset.replicate k 2).toFinset,
      ((Multiset.replicate k 2).count n).factorial = k.factorial := by
    rw [Multiset.toFinset_replicate]
    split_ifs with hk0
    · simp [hk0]
    · rw [prod_singleton, Multiset.count_replicate_self]
  rw [hprod, Multiset.sum_replicate, Multiset.prod_replicate, smul_eq_mul, hk,
    show k + k - k * 2 = 0 by omega, Nat.factorial_zero, one_mul, ← Nat.doubleFactorial_two_mul,
    show 2 * k = k + k by ring, pairing_factorial_eq] at hmul
  rw [hcard, hk]
  exact Nat.eq_of_mul_eq_mul_right (Nat.doubleFactorial_pos _) hmul

/-! ### The pairings with given destination classes

A pairing `σ` with `c ∘ σ = τ` sends the elements of class `x` and destination `y` to those of
class `y` and destination `x`. It is therefore a bijection between these two sets for `x < y`, and
a pairing of the elements of class and destination `x`. -/

omit [Fintype S] [DecidableEq S] in
/-- The permutations that preserve the blocks of `β` and satisfy `P` correspond to the families
of permutations of the blocks satisfying `R`, when `P σ` says that each block of `σ` satisfies
`R`. -/
private theorem pairing_card_blocks {J : Type*} [Fintype J] [DecidableEq J] (β : S → J)
    (P : Perm S → Prop) (R : ∀ j, Perm {s // β s = j} → Prop)
    (hP : ∀ σ, P σ → ∀ s, β (σ s) = β s)
    (hPR : ∀ σ (h : ∀ s, β (σ s) = β s),
      P σ ↔ ∀ j, R j (σ.subtypePerm (p := fun s => β s = j) fun s => by rw [h s])) :
    Nat.card {σ // P σ} = ∏ j, Nat.card {π // R j π} := by
  rw [← Nat.card_pi]
  apply Nat.card_congr
  exact {
    toFun := fun σ j => ⟨σ.1.subtypePerm (p := fun s => β s = j) fun s => by rw [hP σ.1 σ.2 s],
      (hPR σ.1 (hP σ.1 σ.2)).1 σ.2 j⟩
    invFun := fun π => ⟨DomMulAct.stabilizerEquiv_invFun_aux (f := β) fun j => (π j).1, by
      refine (hPR _ (DomMulAct.comp_stabilizerEquiv_invFun (f := β) fun j => (π j).1)).2
        fun j => ?_
      convert (π j).2
      ext ⟨s, hs⟩
      exact DomMulAct.stabilizerEquiv_invFun_eq (fun j => (π j).1) hs⟩
    left_inv := fun σ => by
      ext s
      rfl
    right_inv := fun π => by
      funext j
      ext ⟨s, hs⟩
      exact DomMulAct.stabilizerEquiv_invFun_eq (fun j => (π j).1) hs }

section Swap

variable {B : Type*} [Fintype B] [DecidableEq B] (p : B → Prop) [DecidablePred p]

/-- The pairings of `B` that exchange the elements with property `p` and those without
correspond to the bijections between the two parts. -/
private def pairingSwapEquiv :
    ({b // p b} ≃ {b // ¬ p b}) ≃ {π : Perm B // IsPairing π ∧ ∀ b, (p (π b) ↔ ¬ p b)} where
  toFun e :=
    have hp : ∀ b, (p (if h : p b then (e ⟨b, h⟩).1 else (e.symm ⟨b, h⟩).1) ↔ ¬ p b) := by
      intro b
      by_cases h : p b
      · simp only [h, dite_true, not_true_eq_false, iff_false]
        exact (e ⟨b, h⟩).2
      · simp only [h, dite_false, not_false_eq_true, iff_true]
        exact (e.symm ⟨b, h⟩).2
    have hinv : Function.Involutive
        (fun b => if h : p b then (e ⟨b, h⟩).1 else (e.symm ⟨b, h⟩).1) := by
      intro b
      by_cases h : p b
      · have h' : ¬ p (e ⟨b, h⟩).1 := (e ⟨b, h⟩).2
        simp [h, h']
      · have h' : p (e.symm ⟨b, h⟩).1 := (e.symm ⟨b, h⟩).2
        simp [h, h']
    ⟨Function.Involutive.toPerm _ hinv, isPairing_iff_forall.2 fun b =>
      ⟨hinv b, fun hb => by
        have := hp b
        simp only [Function.Involutive.coe_toPerm] at hb ⊢
        rw [hb] at this
        tauto⟩, hp⟩
  invFun π :=
    { toFun := fun a => ⟨π.1 a, fun h => (π.2.2 a).1 h a.2⟩
      invFun := fun a => ⟨π.1 a, (π.2.2 a).2 a.2⟩
      left_inv := fun a => Subtype.ext (pairing_apply_apply π.2.1 a)
      right_inv := fun a => Subtype.ext (pairing_apply_apply π.2.1 a) }
  left_inv e := by
    ext a
    show (if h : p a.1 then (e ⟨a.1, h⟩).1 else (e.symm ⟨a.1, h⟩).1) = (e a).1
    rw [dite_eq_left a.2]
  right_inv π := by
    ext b
    show (if h : p b then _ else _) = _
    split_ifs <;> rfl

omit [DecidableEq B] in
/-- The pairings exchanging two parts of the same size `m` number `m!`. -/
private theorem pairing_card_swap
    (h : Fintype.card {b // p b} = Fintype.card {b // ¬ p b}) :
    Nat.card {π : Perm B // IsPairing π ∧ ∀ b, (p (π b) ↔ ¬ p b)} =
      (Fintype.card {b // p b}).factorial := by
  classical
  rw [← Nat.card_congr (pairingSwapEquiv p), Nat.card_eq_fintype_card,
    Fintype.card_equiv (Fintype.equivOfCardEq h)]

end Swap

omit [Fintype S] [DecidableEq S] in
/-- The unordered pair of two classes, as `(min, max)`. -/
private theorem pairing_minmax_eq [LinearOrder C] {a b x y : C} :
    (min a b, max a b) = (x, y) ↔ (a = x ∧ b = y ∨ a = y ∧ b = x) ∧ x ≤ y := by
  rcases le_total a b with h | h
  · rw [min_eq_left h, max_eq_right h, Prod.mk.injEq]
    constructor
    · rintro ⟨rfl, rfl⟩
      exact ⟨Or.inl ⟨rfl, rfl⟩, h⟩
    · rintro ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, hxy⟩
      · exact ⟨rfl, rfl⟩
      · obtain rfl := le_antisymm h hxy
        exact ⟨rfl, rfl⟩
  · rw [min_eq_right h, max_eq_left h, Prod.mk.injEq]
    constructor
    · rintro ⟨rfl, rfl⟩
      exact ⟨Or.inr ⟨rfl, rfl⟩, h⟩
    · rintro ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, hxy⟩
      · obtain rfl := le_antisymm h hxy
        exact ⟨rfl, rfl⟩
      · exact ⟨rfl, rfl⟩

omit [DecidableEq S] in
/-- The elements of a subtype with a property, counted in the ambient type. -/
private theorem pairing_card_subtype_filter (p q : S → Prop) [DecidablePred p] [DecidablePred q] :
    #{s : {s // p s} | q s.1} = #{s | p s ∧ q s} := by
  rw [← Fintype.card_subtype, ← Fintype.card_subtype]
  exact Fintype.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter p q)

/-- The pairings `σ` with `c ∘ σ = τ`, when `τ` has `M x y` elements of class `x` with value `y`,
number `∏_{x < y} M_xy! ∏_x (M_xx - 1)!!` (Peixoto 2012, Eq. (38)): a bijection between the
elements of class `x` and destination `y` and those of class `y` and destination `x` for
`x < y`, and a pairing of the elements of class and destination `x`. -/
private theorem pairing_card_dest [Fintype C] [LinearOrder C] (τ : S → C) {M : C → C → ℕ}
    (hsymm : ∀ x y, M x y = M y x) (heven : ∀ x, Even (M x x))
    (hτ : ∀ x y, #{s | c s = x ∧ τ s = y} = M x y) :
    Nat.card {σ : Perm S // IsPairing σ ∧ ∀ s, c (σ s) = τ s} =
      (∏ x, ∏ y with x < y, (M x y).factorial) * ∏ x, (M x x - 1).doubleFactorial := by
  set β : S → C × C := fun s => (min (c s) (τ s), max (c s) (τ s)) with hβ
  have hβ' : ∀ s x y, β s = (x, y) ↔ (c s = x ∧ τ s = y ∨ c s = y ∧ τ s = x) ∧ x ≤ y :=
    fun s x y => pairing_minmax_eq
  rw [pairing_card_blocks β _ (fun j π => IsPairing π ∧ ∀ b, c (π b).1 = τ b.1)
    (fun σ hσ s => by
      simp only [hβ, hσ.2 s, ← hσ.2 (σ s), pairing_apply_apply hσ.1, min_comm, max_comm])
    (fun σ h => by
      simp only [isPairing_iff_forall, Perm.subtypePerm_apply, Subtype.ext_iff, ne_eq]
      constructor
      · rintro ⟨h1, h2⟩ j
        exact ⟨fun b => h1 b, fun b => h2 b⟩
      · intro h'
        exact ⟨fun s => (h' (β s)).1 ⟨s, rfl⟩, fun s => (h' (β s)).2 ⟨s, rfl⟩⟩)]
  rw [Fintype.prod_prod_type, ← prod_mul_distrib]
  refine prod_congr rfl fun x _ => ?_
  rw [prod_filter, ← Fintype.prod_ite_eq x (fun _ => (M x x - 1).doubleFactorial),
    ← prod_mul_distrib]
  refine prod_congr rfl fun y _ => ?_
  rcases lt_trichotomy x y with hxy | rfl | hxy
  · -- a bijection between the elements of class `x` going to `y` and those of class `y` going
    -- to `x`
    rw [ite_eq_left hxy, ite_eq_right hxy.ne, mul_one]
    have hmem : ∀ b : {s // β s = (x, y)},
        (c b.1 = x ∧ τ b.1 = y) ∨ (c b.1 = y ∧ τ b.1 = x) := fun b => ((hβ' _ _ _).1 b.2).1
    have hL : Fintype.card {b : {s // β s = (x, y)} // c b.1 = x} = M x y := by
      rw [Fintype.card_subtype,
        pairing_card_subtype_filter (fun s => β s = (x, y)) (fun s => c s = x), ← hτ x y]
      congr 1
      ext s
      simp only [mem_filter, mem_univ, true_and, hβ']
      constructor
      · rintro ⟨⟨⟨h1, h2⟩ | ⟨h1, h2⟩, -⟩, h3⟩
        · exact ⟨h1, h2⟩
        · exact absurd (h1.symm.trans h3) hxy.ne'
      · rintro ⟨h1, h2⟩
        exact ⟨⟨Or.inl ⟨h1, h2⟩, hxy.le⟩, h1⟩
    have hR : Fintype.card {b : {s // β s = (x, y)} // ¬ c b.1 = x} = M x y := by
      rw [Fintype.card_subtype,
        pairing_card_subtype_filter (fun s => β s = (x, y)) (fun s => ¬ c s = x), hsymm, ← hτ y x]
      congr 1
      ext s
      simp only [mem_filter, mem_univ, true_and, hβ']
      constructor
      · rintro ⟨⟨⟨h1, h2⟩ | ⟨h1, h2⟩, -⟩, h3⟩
        · exact absurd h1 h3
        · exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩
        exact ⟨⟨Or.inr ⟨h1, h2⟩, hxy.le⟩, fun h => hxy.ne (h.symm.trans h1)⟩
    rw [← hL, ← pairing_card_swap (fun b : {s // β s = (x, y)} => c b.1 = x) (hL.trans hR.symm)]
    refine Nat.card_congr (Equiv.subtypeEquivRight fun π => and_congr_right fun _ =>
      forall_congr' fun b => ?_)
    rcases hmem b with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hmem (π b) with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;>
      simp [h1, h2, h3, hxy.ne, hxy.ne']
  · -- a pairing of the elements of class and destination `x`
    rw [ite_eq_right (lt_irrefl x), ite_eq_left rfl, one_mul]
    have hdiag : ∀ s, β s = (x, x) ↔ c s = x ∧ τ s = x := fun s => by
      rw [hβ']
      simp
    have hcard : Fintype.card {s // β s = (x, x)} = M x x := by
      rw [Fintype.card_subtype, ← hτ x x]
      congr 1
      ext s
      simp only [mem_filter, mem_univ, true_and, hdiag]
    rw [← hcard, ← card_isPairing (hcard ▸ heven x)]
    refine Nat.card_congr (Equiv.subtypeEquivRight fun π => and_iff_left_of_imp fun _ b => ?_)
    rw [((hdiag _).1 (π b).2).1, ((hdiag _).1 b.2).2]
  · -- no element has the class pair `(x, y)` with `y < x`
    have hxy : y < x := hxy
    rw [ite_eq_right (not_lt_of_gt hxy), ite_eq_right (ne_of_gt hxy), mul_one]
    have hempty : IsEmpty {s // β s = (x, y)} :=
      ⟨fun b => not_le_of_gt hxy ((hβ' _ _ _).1 b.2).2⟩
    rw [Nat.card_congr (Equiv.subtypeUnivEquiv fun π =>
      ⟨isPairing_iff_forall.2 fun b => hempty.elim b, fun b => hempty.elim b⟩),
      Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_eq_zero, Nat.factorial_zero]

/-- Two functions whose fibers have the same sizes differ by a permutation of the domain. -/
private theorem pairing_exists_perm_comp {α ι : Type*} [Fintype α] [DecidableEq ι] (f f₀ : α → ι)
    (H : ∀ y, Fintype.card {a // f a = y} = Fintype.card {a // f₀ a = y}) :
    ∃ h : Perm α, ∀ a, f₀ (h a) = f a :=
  ⟨(Equiv.sigmaFiberEquiv f).symm.trans ((Equiv.sigmaCongrRight fun y =>
    Fintype.equivOfCardEq (H y)).trans (Equiv.sigmaFiberEquiv f₀)),
    fun a => ((Fintype.equivOfCardEq (H (f a))) ⟨a, rfl⟩).2⟩

omit [Fintype S] [DecidableEq S] in
/-- The functions on a set of size `n = ∑_y m_y` with fibers of sizes `m_y` number
`n! / ∏_y m_y!`: the permutations of the set act on them transitively, each fiber of the action
on a fixed function being a coset of the permutations preserving it, of size `∏_y m_y!`. -/
private theorem pairing_card_fiber_sizes {α : Type*} [Fintype α] [DecidableEq α] [Fintype C]
    (m : C → ℕ) (hm : ∑ y, m y = Fintype.card α) :
    Nat.card {f : α → C // ∀ y, #{a | f a = y} = m y} = Nat.multinomial univ m := by
  obtain ⟨f₀, hf₀⟩ : ∃ f₀ : α → C, ∀ y, #{a | f₀ a = y} = m y := by
    let e : α ≃ Σ y, Fin (m y) := Fintype.equivOfCardEq (by simp [hm])
    refine ⟨fun a => (e a).1, fun y => ?_⟩
    rw [← Fintype.card_subtype, Fintype.card_congr (e.subtypeEquiv (q := fun p => p.1 = y)
      fun _ => Iff.rfl), Fintype.card_congr (Equiv.sigmaSubtype y), Fintype.card_fin]
  have hfib : ∀ f : {f : α → C // ∀ y, #{a | f a = y} = m y},
      Nat.card {g : Perm α // (fun a => f₀ (g a)) = f.1} = ∏ y, (m y).factorial := by
    intro f
    obtain ⟨h, hh⟩ := pairing_exists_perm_comp f.1 f₀ fun y => by
      rw [Fintype.card_subtype, Fintype.card_subtype, f.2, hf₀]
    rw [Nat.card_congr (Equiv.subtypeEquiv (q := fun g : Perm α => f₀ ∘ ⇑g = f₀)
      (Equiv.mulRight h⁻¹)
      fun g => ?_), Nat.card_eq_fintype_card, DomMulAct.stabilizer_card]
    · simp only [Fintype.card_subtype, hf₀]
    · simp only [funext_iff, Function.comp_apply, Equiv.coe_mulRight, Perm.mul_apply]
      constructor
      · intro hg a
        rw [hg, ← hh]
        simp
      · intro hg a
        rw [← hh, ← hg (h a)]
        simp
  have hsigma := Nat.card_congr (Equiv.sigmaSubtypeFiberEquiv (fun g : Perm α => fun a => f₀ (g a))
    (fun f => ∀ y, #{a | f a = y} = m y) fun g y => by
      rw [← hf₀ y, ← Fintype.card_subtype, ← Fintype.card_subtype]
      exact Fintype.card_congr (g.subtypeEquiv (p := fun a => f₀ (g a) = y)
        (q := fun a => f₀ a = y) fun _ => Iff.rfl))
  rw [Nat.card_sigma] at hsigma
  simp only [hfib] at hsigma
  rw [sum_const, card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card (α := Perm α), Fintype.card_perm] at hsigma
  have hspec := Nat.multinomial_spec univ m
  rw [hm, ← hsigma, mul_comm] at hspec
  exact (Nat.eq_of_mul_eq_mul_right (prod_pos fun y _ => Nat.factorial_pos _) hspec).symm

omit [DecidableEq S] in
/-- The value of a family of functions on the classes at an element, read in its class. -/
private theorem pairing_apply_mk [Fintype C] (M : C → C → ℕ)
    (g : ∀ x, {f : {s // c s = x} → C // ∀ y, #{s | f s = y} = M x y}) (x : C)
    (s : {s // c s = x}) : (g (c s.1)).1 ⟨s.1, rfl⟩ = (g x).1 s := by
  obtain ⟨s, rfl⟩ := s
  rfl

omit [DecidableEq S] in
/-- A destination map is a function on each class. -/
private def pairingDestEquiv [Fintype C] (M : C → C → ℕ) :
    {τ : S → C // ∀ x y, #{s | c s = x ∧ τ s = y} = M x y} ≃
      ∀ x, {f : {s // c s = x} → C // ∀ y, #{s | f s = y} = M x y} where
  toFun τ x := ⟨fun s => τ.1 s.1, fun y =>
    (pairing_card_subtype_filter (fun s => c s = x) (fun s => τ.1 s = y)).trans (τ.2 x y)⟩
  invFun g := ⟨fun s => (g (c s)).1 ⟨s, rfl⟩, fun x y => by
    rw [← pairing_card_subtype_filter (fun s => c s = x) (fun s => (g (c s)).1 ⟨s, rfl⟩ = y)]
    simpa only [pairing_apply_mk] using (g x).2 y⟩
  left_inv τ := rfl
  right_inv g := by
    funext x
    ext s
    exact pairing_apply_mk c M g x s

/-- The destination maps `τ` with `M x y` elements of class `x` and value `y` number
`∏_x d_x! / ∏_y M_xy!` (Peixoto 2012, Eq. (37)): on each class, a function with fibers of sizes
`M x y`. -/
private theorem pairing_card_dest_maps [Fintype C] (M : C → C → ℕ)
    (hrow : ∀ x, ∑ y, M x y = #{s | c s = x}) :
    Nat.card {τ : S → C // ∀ x y, #{s | c s = x ∧ τ s = y} = M x y} =
      ∏ x, Nat.multinomial univ (M x) := by
  rw [Nat.card_congr (pairingDestEquiv c M), Nat.card_pi]
  refine prod_congr rfl fun x _ => pairing_card_fiber_sizes (M x) ?_
  rw [hrow, Fintype.card_subtype]

end ClassPairs

variable (c : S → C)

/-- The pairings with class-pair counts `M` (symmetric, even diagonal, rows adding up to the class
sizes) number `∏_x (d_x! / ∏_y M_xy!) ∏_{x < y} M_xy! ∏_x (M_xx - 1)!!`.

Proof (Peixoto 2012, Eqs. (37) to (39)): a pairing `σ` with counts `M` is its destination map
`τ = c ∘ σ`, with `M x y` elements of class `x` and value `y`, of which there are
`∏_x d_x! / ∏_y M_xy!`, together with a pairing `σ` with `c ∘ σ = τ`, of which there are
`∏_{x < y} M_xy! ∏_x (M_xx - 1)!!` for each `τ`. -/
theorem card_isPairing_classPairCount [Fintype C] [LinearOrder C] {M : C → C → ℕ}
    (hsymm : ∀ x y, M x y = M y x) (heven : ∀ x, Even (M x x))
    (hrow : ∀ x, ∑ y, M x y = #{s | c s = x}) :
    Nat.card {σ : Perm S // IsPairing σ ∧ classPairCount c σ = M} =
      (∏ x, Nat.multinomial univ (M x)) * (∏ x, ∏ y with x < y, (M x y).factorial) *
        ∏ x, (M x x - 1).doubleFactorial := by
  rw [mul_assoc, ← pairing_card_dest_maps c M hrow,
    ← Nat.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter IsPairing
      fun σ => classPairCount c σ = M),
    ← Nat.card_congr (Equiv.sigmaSubtypeFiberEquivSubtype
      (fun σ : {σ : Perm S // IsPairing σ} => fun s => c (σ.1 s))
      (q := fun τ => ∀ x y, #{s | c s = x ∧ τ s = y} = M x y) fun σ => by
        simp only [funext_iff, classPairCount]),
    Nat.card_sigma]
  have hfib : ∀ τ : {τ : S → C // ∀ x y, #{s | c s = x ∧ τ s = y} = M x y},
      Nat.card {σ : {σ : Perm S // IsPairing σ} // (fun s => c (σ.1 s)) = τ.1} =
        (∏ x, ∏ y with x < y, (M x y).factorial) * ∏ x, (M x x - 1).doubleFactorial := by
    intro τ
    rw [← pairing_card_dest c τ.1 hsymm heven τ.2]
    exact Nat.card_congr ((Equiv.subtypeSubtypeEquivSubtypeInter IsPairing
      (fun σ : Perm S => (fun s => c (σ s)) = τ.1)).trans
      (Equiv.subtypeEquivRight fun σ => and_congr_right fun _ => funext_iff))
  simp only [hfib, sum_const, card_univ, smul_eq_mul, Nat.card_eq_fintype_card]

omit [Fintype S] [DecidableEq S] in
/-- A product of a symmetric function over the ordered pairs: the pairs `x < y` twice, and the
diagonal. -/
private theorem pairing_prod_symm [Fintype C] [LinearOrder C] {f : C → C → ℕ}
    (hf : ∀ x y, f x y = f y x) :
    ∏ x, ∏ y, f x y = (∏ x, ∏ y with x < y, f x y) ^ 2 * ∏ x, f x x := by
  have hsplit : ∀ x y, f x y = (if x < y then f x y else 1) * (if x = y then f x y else 1) *
      (if y < x then f x y else 1) := by
    intro x y
    rcases lt_trichotomy x y with h | rfl | h
    · simp [h, h.ne, not_lt_of_gt h]
    · simp
    · simp [h, h.ne', not_lt_of_gt h]
  have hlow : ∏ x, ∏ y with y < x, f x y = ∏ x, ∏ y with x < y, f x y := by
    simp only [prod_filter]
    rw [prod_comm]
    exact prod_congr rfl fun x _ => prod_congr rfl fun y _ => by rw [hf]
  calc ∏ x, ∏ y, f x y
      = ∏ x, ∏ y, ((if x < y then f x y else 1) * (if x = y then f x y else 1) *
          (if y < x then f x y else 1)) :=
        prod_congr rfl fun x _ => prod_congr rfl fun y _ => hsplit x y
    _ = (∏ x, ∏ y with x < y, f x y) * (∏ x, f x x) * ∏ x, ∏ y with y < x, f x y := by
        simp only [prod_mul_distrib, prod_filter, Fintype.prod_ite_eq]
    _ = (∏ x, ∏ y with x < y, f x y) ^ 2 * ∏ x, f x x := by
        rw [hlow]
        ring

/-- The count of `card_isPairing_classPairCount`, multiplied out:
`#{σ} · ∏_{x < y} M_xy! · ∏_x M_xx!! = ∏_x d_x!`. -/
theorem card_isPairing_classPairCount_mul [Fintype C] [LinearOrder C] {M : C → C → ℕ}
    (hsymm : ∀ x y, M x y = M y x) (heven : ∀ x, Even (M x x))
    (hrow : ∀ x, ∑ y, M x y = #{s | c s = x}) :
    Nat.card {σ : Perm S // IsPairing σ ∧ classPairCount c σ = M} *
        (∏ x, ∏ y with x < y, (M x y).factorial) * ∏ x, (M x x).doubleFactorial =
      ∏ x, (#{s | c s = x}).factorial := by
  have hd : ∀ x, (#{s | c s = x}).factorial =
      (∏ y, (M x y).factorial) * Nat.multinomial univ (M x) := fun x => by
    rw [← hrow x, Nat.multinomial_spec]
  have hsym : ∏ x, ∏ y, (M x y).factorial =
      (∏ x, ∏ y with x < y, (M x y).factorial) ^ 2 * ∏ x, (M x x).factorial :=
    pairing_prod_symm fun x y => by rw [hsymm]
  have hdf : ∏ x, (M x x).factorial =
      (∏ x, (M x x - 1).doubleFactorial) * ∏ x, (M x x).doubleFactorial := by
    rw [← prod_mul_distrib]
    exact prod_congr rfl fun x _ => pairing_factorial_eq _
  rw [card_isPairing_classPairCount c hsymm heven hrow, prod_congr rfl fun x _ => hd x,
    prod_mul_distrib, hsym, hdf]
  ring

end Equiv.Perm
