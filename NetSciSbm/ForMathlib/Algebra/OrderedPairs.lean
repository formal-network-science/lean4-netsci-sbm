module

public import NetworkScience.ForMathlib.Algebra.BigOperators.Sym2
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Ring

/-! # Sums and products over the pairs `i < j` and the diagonal

On a finite linear order, a product over the ordered pairs `(i, j)`, or over the unordered pairs
`{i, j}`, splits into the pairs `i < j` and the diagonal. -/

@[expose] public section

open Finset

namespace Fintype

variable {V : Type*} [Fintype V] [LinearOrder V]

/-- A product over the ordered pairs, as a product over the pairs `i < j`, in both orders, and the
diagonal. -/
@[to_additive /-- A sum over the ordered pairs, as a sum over the pairs `i < j`, in both orders, and
the diagonal. -/]
theorem prod_prod_eq_prod_lt_mul {M : Type*} [CommMonoid M] (f : V → V → M) :
    ∏ i, ∏ j, f i j = (∏ i, ∏ j with i < j, f i j * f j i) * ∏ i, f i i := by
  have hsplit : ∀ i, ∏ j, f i j =
      (∏ j with i < j, f i j) * (∏ j with j < i, f i j) * f i i := fun i => by
    have h : ({j | ¬i < j} : Finset V) = insert i ({j | j < i} : Finset V) := by
      ext j
      simp [le_iff_eq_or_lt]
    rw [← prod_filter_mul_prod_filter_not univ (i < ·), h, prod_insert (by simp), mul_comm (f i i),
      mul_assoc]
  have hswap : ∏ i, ∏ j with j < i, f i j = ∏ i, ∏ j with i < j, f j i := by
    simp only [prod_filter]
    exact prod_comm
  simp only [hsplit, prod_mul_distrib, hswap]

/-- For a function of the unordered pairs, a product over the pairs is one over the pairs `i < j`
and the diagonal. -/
theorem prod_sym2_eq_prod_lt_mul {M : Type*} [CommMonoid M] (f : Sym2 V → M) :
    ∏ z, f z = (∏ i, ∏ j with i < j, f s(i, j)) * ∏ i, f s(i, i) := by
  rw [prod_sym2_eq]
  congr 1
  simp only [prod_filter]
  rw [prod_comm]
  simp only [Sym2.eq_swap]

/-- For a symmetric `f`, the sum over the pairs `i < j` and half the diagonal is half the sum over
the ordered pairs. -/
theorem sum_lt_add_sum_diag_div_two {f : V → V → ℝ} (hf : ∀ i j, f i j = f j i) :
    ∑ i, ∑ j with i < j, f i j + ∑ i, f i i / 2 = (∑ i, ∑ j, f i j) / 2 := by
  rw [sum_sum_eq_sum_lt_add, add_div, sum_div, sum_div]
  refine congrArg₂ _ (Finset.sum_congr rfl fun i _ => ?_) rfl
  rw [sum_div]
  exact Finset.sum_congr rfl fun j _ => by rw [hf j i]; ring

end Fintype
