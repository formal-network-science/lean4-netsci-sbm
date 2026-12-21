module

public import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Tactic.Ring

/-! # The number of compositions

The tuples on a nonempty finite type `ι` with positive entries and sum `n`, the compositions of
`n ≥ 1` into `|ι|` parts, number `C(n - 1, |ι| - 1)`: subtracting `1` from each entry leaves the
tuples with sum `n - |ι|`, which stars and bars counts. -/

@[expose] public section

namespace Finset

/-- **Compositions**: the tuples `x : ι → ℕ` with positive entries and sum `n ≥ 1` number
`C(n - 1, |ι| - 1)`. -/
theorem card_piAntidiag_univ_filter_pos {ι : Type*} [DecidableEq ι] [Fintype ι] [Nonempty ι]
    {n : ℕ} (hn : 0 < n) :
    #{x ∈ piAntidiag (univ : Finset ι) n | ∀ i, 0 < x i} =
      (n - 1).choose (Fintype.card ι - 1) := by
  set c := Fintype.card ι with hc
  have hc0 : 0 < c := Fintype.card_pos
  have hsum : ∀ x : ι → ℕ, (∀ i, 0 < x i) → ∑ i, x i = ∑ i, (x i - 1) + c := fun x hx => by
    rw [hc, ← card_univ, card_eq_sum_ones, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => (Nat.sub_add_cancel (hx i)).symm
  rcases le_or_gt c n with hcn | hcn
  · have hstars : #(piAntidiag (univ : Finset ι) (n - c)) = (n - 1).choose (c - 1) := by
      have h := card_finsuppAntidiag_nat_eq_choose (s := (univ : Finset ι)) (n - c)
      rw [finsuppAntidiag, card_map, card_attach, card_univ, ← hc,
        show c + (n - c) - 1 = n - 1 by omega] at h
      rw [h]
      exact Nat.choose_symm_of_eq_add (by omega)
    rw [← hstars]
    refine card_nbij' (fun x i => x i - 1) (fun y i => y i + 1) ?_ ?_ ?_ ?_
    · intro x hx
      obtain ⟨hx1, hx2⟩ : ∑ i, x i = n ∧ ∀ i, 0 < x i := by simpa using hx
      have := hsum x hx2
      simpa using (show ∑ i, (x i - 1) = n - c by omega)
    · intro y hy
      have hy' : ∑ i, y i = n - c := by simpa using hy
      have := hsum (fun i => y i + 1) fun _ => Nat.succ_pos _
      simp only [Nat.add_sub_cancel] at this
      simpa using (show ∑ i, (y i + 1) = n by omega)
    · intro x hx
      have hx' : ∑ i, x i = n ∧ ∀ i, 0 < x i := by simpa using hx
      exact funext fun i => Nat.sub_add_cancel (hx'.2 i)
    · exact fun y _ => funext fun i => Nat.add_sub_cancel _ _
  · rw [Nat.choose_eq_zero_of_lt (by omega), card_eq_zero, filter_eq_empty_iff]
    intro x hx hpos
    have h1 : ∑ i, x i = n := (mem_piAntidiag.1 hx).1
    have := hsum x hpos
    omega

end Finset
