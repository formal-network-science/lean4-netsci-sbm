module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Sym.NatCard

/-! # Subsets and multisets with prescribed counts in each class

A map `f : α → γ` sorts the elements of a finite set `U` into classes `U_x = {a ∈ U | f a = x}`.
The subsets of `U` with exactly `k x` elements in each class `U_x` are counted by
`∏_x C(|U_x|, k x)`, and the multisets of elements of `U` with `k x` elements (with multiplicity)
in each class by `∏_x multichoose(|U_x|, k x)`. -/

@[expose] public section

open Finset

namespace Finset

variable {α γ : Type*} [DecidableEq α] [Fintype γ] [DecidableEq γ]

/-- The subsets of `U` with exactly `k x` elements in each class `{a ∈ U | f a = x}` number
`∏_x C(|{a ∈ U | f a = x}|, k x)`. -/
theorem card_powerset_filter_card_fiber_eq (U : Finset α) (f : α → γ) (k : γ → ℕ) :
    #{F ∈ U.powerset | ∀ x, #{a ∈ F | f a = x} = k x} =
      ∏ x, (#{a ∈ U | f a = x}).choose (k x) := by
  -- the pieces F ∩ U_x, one in each class
  set T := Fintype.piFinset (fun x => ({a ∈ U | f a = x} : Finset α).powersetCard (k x)) with hT
  have hcard : #T = ∏ x, (#{a ∈ U | f a = x}).choose (k x) := by
    rw [hT, Fintype.card_piFinset]
    exact prod_congr rfl fun x _ => card_powersetCard _ _
  rw [← hcard]
  refine card_nbij' (fun F x => {a ∈ F | f a = x}) (fun G => univ.biUnion G) ?_ ?_ ?_ ?_
  · intro F hF
    simp only [mem_coe, mem_filter, mem_powerset] at hF
    simp only [mem_coe, hT, Fintype.mem_piFinset, mem_powersetCard]
    intro x
    refine ⟨fun a ha => ?_, hF.2 x⟩
    simp only [mem_filter] at ha ⊢
    exact ⟨hF.1 ha.1, ha.2⟩
  · intro G hG
    simp only [mem_coe, hT, Fintype.mem_piFinset, mem_powersetCard] at hG
    simp only [mem_coe, mem_filter, mem_powerset]
    have hsub : ∀ x, ∀ a ∈ G x, a ∈ U ∧ f a = x := fun x a ha => by
      have := (hG x).1 ha; simpa using this
    refine ⟨fun a ha => ?_, fun x => ?_⟩
    · obtain ⟨y, -, hy⟩ := mem_biUnion.mp ha
      exact (hsub y a hy).1
    · rw [← (hG x).2]
      congr 1
      ext a
      simp only [mem_filter, mem_biUnion, mem_univ, true_and]
      constructor
      · rintro ⟨⟨y, hy⟩, rfl⟩
        rwa [(hsub y a hy).2]
      · intro ha
        exact ⟨⟨x, ha⟩, (hsub x a ha).2⟩
  · intro F hF
    simp only [mem_coe, mem_filter, mem_powerset] at hF
    ext a
    simp only [mem_biUnion, mem_univ, true_and, mem_filter]
    exact ⟨fun ⟨_, h, _⟩ => h, fun h => ⟨f a, h, rfl⟩⟩
  · intro G hG
    simp only [mem_coe, hT, Fintype.mem_piFinset, mem_powersetCard] at hG
    have hsub : ∀ x, ∀ a ∈ G x, a ∈ U ∧ f a = x := fun x a ha => by
      have := (hG x).1 ha; simpa using this
    funext x
    ext a
    simp only [mem_filter, mem_biUnion, mem_univ, true_and]
    constructor
    · rintro ⟨⟨y, hy⟩, rfl⟩
      rwa [(hsub y a hy).2]
    · intro ha
      exact ⟨⟨x, ha⟩, (hsub x a ha).2⟩

/-- A multiset is the sum of its parts in the classes `{a | f a = x}`. -/
private theorem sum_filter_fiber (f : α → γ) (m : Multiset α) :
    ∑ x, m.filter (f · = x) = m := by
  ext a
  rw [Multiset.count_sum']
  simp only [Multiset.count_filter]
  rw [Finset.sum_ite_eq univ (f a) (fun _ => m.count a)]
  simp

/-- Multisets `G x` with their elements in the classes `{a ∈ U | f a = x}`: the part of their sum
in the class of `y` is `G y`. -/
private theorem filter_sum_fiber (U : Finset α) (f : α → γ)
    (G : ∀ x, Multiset {a // a ∈ ({a ∈ U | f a = x} : Finset α)}) (y : γ) :
    (∑ x, (G x).map Subtype.val).filter (f · = y) = (G y).map Subtype.val := by
  have hmem : ∀ x, ∀ a ∈ (G x).map Subtype.val, f a = x := by
    intro x a ha
    obtain ⟨b, -, rfl⟩ := Multiset.mem_map.mp ha
    exact (mem_filter.mp b.2).2
  ext a
  rw [Multiset.count_filter, Multiset.count_sum']
  split_ifs with h
  · rw [Finset.sum_eq_single y]
    · intro x _ hxy
      exact Multiset.count_eq_zero.mpr fun ha => hxy (h ▸ (hmem x a ha).symm)
    · simp
  · exact (Multiset.count_eq_zero.mpr fun ha => h (hmem y a ha)).symm

/-- The multisets of elements of `U` with exactly `k x` elements, counted with multiplicity, in
each class `{a ∈ U | f a = x}` number `∏_x multichoose(|{a ∈ U | f a = x}|, k x)`. -/
theorem natCard_multiset_filter_card_fiber_eq (U : Finset α) (f : α → γ) (k : γ → ℕ) :
    Nat.card {m : Multiset α // (∀ a ∈ m, a ∈ U) ∧ ∀ x, (m.filter (f · = x)).card = k x} =
      ∏ x, Nat.multichoose (#{a ∈ U | f a = x}) (k x) := by
  -- a multiset splits into its parts in the classes, one multiset of size `k x` in each class
  let e : {m : Multiset α // (∀ a ∈ m, a ∈ U) ∧ ∀ x, (m.filter (f · = x)).card = k x} ≃
      ∀ x, Sym {a // a ∈ ({a ∈ U | f a = x} : Finset α)} (k x) :=
    { toFun := fun m x =>
        ⟨(m.1.filter (f · = x)).pmap Subtype.mk fun a ha =>
            mem_filter.mpr ⟨m.2.1 a (Multiset.mem_of_mem_filter ha),
              (Multiset.mem_filter.mp ha).2⟩,
          by rw [Multiset.card_pmap]; exact m.2.2 x⟩
      invFun := fun G => by
        refine ⟨∑ x, (G x).toMultiset.map Subtype.val, fun a ha => ?_, fun y => ?_⟩
        · obtain ⟨x, -, hx⟩ := Multiset.mem_sum.mp ha
          obtain ⟨b, -, rfl⟩ := Multiset.mem_map.mp hx
          exact (mem_filter.mp b.2).1
        · rw [filter_sum_fiber U f (fun x => (G x).toMultiset) y, Multiset.card_map]
          exact (G y).2
      left_inv := fun m => by
        apply Subtype.ext
        simp only [Sym.coe_mk, Multiset.map_pmap, Multiset.pmap_eq_map, Multiset.map_id']
        exact sum_filter_fiber f m.1
      right_inv := fun G => by
        funext y
        apply Sym.ext
        apply Multiset.map_injective Subtype.val_injective
        simp only [Sym.coe_mk, Multiset.map_pmap, Multiset.pmap_eq_map, Multiset.map_id']
        exact filter_sum_fiber U f (fun x => (G x).toMultiset) y }
  rw [Nat.card_congr e, Nat.card_pi]
  refine prod_congr rfl fun x _ => ?_
  rw [Sym.natCard_sym_eq_multichoose, Nat.card_eq_finsetCard]

end Finset
