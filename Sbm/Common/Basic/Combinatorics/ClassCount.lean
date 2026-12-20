module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Finset.Powerset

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

/-- The multisets of elements of `U` with exactly `k x` elements, counted with multiplicity, in
each class `{a ∈ U | f a = x}` number `∏_x multichoose(|{a ∈ U | f a = x}|, k x)`. -/
theorem natCard_multiset_filter_card_fiber_eq (U : Finset α) (f : α → γ) (k : γ → ℕ) :
    Nat.card {m : Multiset α // (∀ a ∈ m, a ∈ U) ∧ ∀ x, (m.filter (f · = x)).card = k x} =
      ∏ x, Nat.multichoose (#{a ∈ U | f a = x}) (k x) := by
  sorry

end Finset
