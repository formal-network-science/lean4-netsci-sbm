module

public import NetworkScience.ForMathlib.Algebra.BigOperators.DyadSum
public import NetworkScience.ForMathlib.Algebra.BigOperators.Sym2

/-! # Products over the unordered pairs, and sums over the pairs in a common fibre

On a finite linear order, a product over the unordered pairs `{i, j}` splits into the pairs `i < j`
and the diagonal, as one over the ordered pairs does (`Fintype.prod_prod_eq_prod_lt_mul`, in
NetworkScience). For a map `b`, the pairs with `b i = b j` are those inside a fibre of `b`
(`Fintype.sum_sum_sum_ite_and_eq`). -/

@[expose] public section

open Finset

namespace Fintype

variable {V : Type*} [Fintype V] [LinearOrder V]

/-- For a function of the unordered pairs, a product over the pairs is one over the pairs `i < j`
and the diagonal. -/
theorem prod_sym2_eq_prod_lt_mul {M : Type*} [CommMonoid M] (f : Sym2 V → M) :
    ∏ z, f z = (∏ i, ∏ j with i < j, f s(i, j)) * ∏ i, f s(i, i) := by
  rw [prod_sym2_eq]
  congr 1
  simp only [prod_filter]
  rw [prod_comm]
  simp only [Sym2.eq_swap]

/-- The pairs with `b i = b j`, grouped by the common value of `b`. -/
theorem sum_sum_sum_ite_and_eq {ι κ M : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    [AddCommMonoid M] (b : ι → κ) (f : ι → ι → M) :
    ∑ r, ∑ i, ∑ j, (if b i = r ∧ b j = r then f i j else 0) =
      ∑ i, ∑ j, if b i = b j then f i j else 0 := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [ite_and, Finset.sum_ite_eq, Finset.mem_univ, ite_true, eq_comm (a := b j)]

end Fintype
