module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.SetTheory.Cardinal.Finite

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
  sorry

/-- The multisets of elements of `U` with exactly `k x` elements, counted with multiplicity, in
each class `{a ∈ U | f a = x}` number `∏_x multichoose(|{a ∈ U | f a = x}|, k x)`. -/
theorem natCard_multiset_filter_card_fiber_eq (U : Finset α) (f : α → γ) (k : γ → ℕ) :
    Nat.card {m : Multiset α // (∀ a ∈ m, a ∈ U) ∧ ∀ x, (m.filter (f · = x)).card = k x} =
      ∏ x, Nat.multichoose (#{a ∈ U | f a = x}) (k x) := by
  sorry

end Finset
