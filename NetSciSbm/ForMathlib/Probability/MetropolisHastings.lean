module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Stochastic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The Metropolis–Hastings kernel on a finite type

From the state `x`, propose `y` with probability `q x y` and accept it with probability
`min (1, π y q y x / (π x q x y))`; otherwise stay at `x`. The kernel is `q x y` times the
acceptance for `y ≠ x`, and the rest of the mass at `x`. The rows of `q` add up to at most `1`: the
missing mass is that of the proposals that are rejected before the acceptance, which stay at `x`.

* `acceptance`, and `mul_acceptance_of_symm`: for a symmetric proposal it is `min (1, π y / π x)`.
* `mul_mul_acceptance_comm`: detailed balance of a step, on any type of states.
* `kernel`, which is row-stochastic (`kernel_mem_rowStochastic`), in detailed balance with `π`
  (`mul_kernel_comm`), and so has it as a stationary law (`vecMul_kernel`).
* `le_kernel_self`, `kernel_pos`: the kernel is positive where the proposal and its reverse are.

N. Metropolis, A. W. Rosenbluth, M. N. Rosenbluth, A. H. Teller, E. Teller, *Equation of state
calculations by fast computing machines*, J. Chem. Phys. 21, 1087 (1953); W. K. Hastings, *Monte
Carlo sampling methods using Markov chains and their applications*, Biometrika 57, 97 (1970),
Section 2.2. -/

@[expose] public section

open Finset Matrix

namespace ProbabilityTheory.MetropolisHastings

variable {S : Type*} {π : S → ℝ} {q : S → S → ℝ}

/-- The probability `min (1, π y q y x / (π x q x y))` to accept the proposal of `y` from `x`. -/
noncomputable def acceptance (π : S → ℝ) (q : S → S → ℝ) (x y : S) : ℝ :=
  min 1 (π y * q y x / (π x * q x y))

theorem acceptance_le_one (π : S → ℝ) (q : S → S → ℝ) (x y : S) : acceptance π q x y ≤ 1 :=
  min_le_left _ _

theorem acceptance_nonneg (hπ : ∀ x, 0 < π x) (hq : ∀ x y, 0 ≤ q x y) (x y : S) :
    0 ≤ acceptance π q x y :=
  le_min zero_le_one (div_nonneg (mul_nonneg (hπ y).le (hq y x)) (mul_nonneg (hπ x).le (hq x y)))

/-- For a symmetric proposal, the accepted mass of a step uses the acceptance `min (1, π y / π x)`
of Metropolis et al. -/
theorem mul_acceptance_of_symm {x y : S} (h : q x y = q y x) :
    q x y * acceptance π q x y = q x y * min 1 (π y / π x) := by
  by_cases h0 : q x y = 0
  · rw [h0, zero_mul, zero_mul]
  · rw [acceptance, ← h, mul_div_mul_right _ _ h0]

/-- **Detailed balance** of a step of the chain, for a positive target and a nonnegative
proposal. -/
theorem mul_mul_acceptance_comm (hπ : ∀ x, 0 < π x) (hq : ∀ x y, 0 ≤ q x y) (x y : S) :
    π x * (q x y * acceptance π q x y) = π y * (q y x * acceptance π q y x) := by
  -- both sides are `min (π x q x y, π y q y x)`
  have key : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a * min 1 (b / a) = min a b := fun a b ha hb => by
    rcases ha.eq_or_lt with rfl | ha
    · rw [zero_mul, min_eq_left hb]
    · rw [mul_min_of_nonneg _ _ ha.le, mul_one, mul_div_cancel₀ _ ha.ne']
  have hx := mul_nonneg (hπ x).le (hq x y)
  have hy := mul_nonneg (hπ y).le (hq y x)
  rw [← mul_assoc, ← mul_assoc, acceptance, acceptance, key _ _ hx hy, key _ _ hy hx, min_comm]

variable [Fintype S] [DecidableEq S]

/-- The Metropolis–Hastings kernel with target `π` and proposal `q`: off the diagonal, the mass of
the accepted proposals; on the diagonal, the rest of the mass of the row. -/
noncomputable def kernel (π : S → ℝ) (q : S → S → ℝ) : Matrix S S ℝ :=
  Matrix.of fun x y => if x = y then 1 - ∑ z ∈ univ.erase x, q x z * acceptance π q x z
    else q x y * acceptance π q x y

theorem kernel_self (π : S → ℝ) (q : S → S → ℝ) (x : S) :
    kernel π q x x = 1 - ∑ z ∈ univ.erase x, q x z * acceptance π q x z := by
  rw [kernel, Matrix.of_apply, ite_eq_left rfl]

theorem kernel_of_ne (π : S → ℝ) (q : S → S → ℝ) {x y : S} (h : x ≠ y) :
    kernel π q x y = q x y * acceptance π q x y := by
  rw [kernel, Matrix.of_apply, ite_eq_right h]

/-- The chain stays at `x` at least as often as the proposal does, since the acceptance is at most
`1`. -/
theorem le_kernel_self (hq : ∀ x y, 0 ≤ q x y) (hq1 : ∀ x, ∑ y, q x y ≤ 1) (x : S) :
    q x x ≤ kernel π q x x := by
  have h1 := hq1 x
  have h2 : ∑ z ∈ univ.erase x, q x z * acceptance π q x z ≤ ∑ z ∈ univ.erase x, q x z :=
    sum_le_sum fun z _ => mul_le_of_le_one_right (hq x z) (acceptance_le_one _ _ _ _)
  rw [← add_sum_erase _ _ (mem_univ x)] at h1
  rw [kernel_self]
  linarith

/-- The Metropolis–Hastings kernel is row-stochastic. -/
theorem kernel_mem_rowStochastic (hπ : ∀ x, 0 < π x) (hq : ∀ x y, 0 ≤ q x y)
    (hq1 : ∀ x, ∑ y, q x y ≤ 1) : kernel π q ∈ rowStochastic ℝ S := by
  refine mem_rowStochastic_iff_sum.2 ⟨fun x y => ?_, fun x => ?_⟩
  · rcases eq_or_ne x y with rfl | h
    · exact (hq x x).trans (le_kernel_self hq hq1 x)
    · rw [kernel_of_ne _ _ h]
      exact mul_nonneg (hq x y) (acceptance_nonneg hπ hq x y)
  · rw [← add_sum_erase _ _ (mem_univ x), kernel_self,
      sum_congr rfl fun y hy => kernel_of_ne π q (ne_of_mem_erase hy).symm, sub_add_cancel]

/-- **Detailed balance** of the Metropolis–Hastings kernel with its target. -/
theorem mul_kernel_comm (hπ : ∀ x, 0 < π x) (hq : ∀ x y, 0 ≤ q x y) (x y : S) :
    π x * kernel π q x y = π y * kernel π q y x := by
  rcases eq_or_ne x y with rfl | h
  · rfl
  · rw [kernel_of_ne _ _ h, kernel_of_ne _ _ h.symm, mul_mul_acceptance_comm hπ hq]

/-- The target is a stationary law of the Metropolis–Hastings kernel, by detailed balance. -/
theorem vecMul_kernel (hπ : ∀ x, 0 < π x) (hq : ∀ x y, 0 ≤ q x y) (hq1 : ∀ x, ∑ y, q x y ≤ 1) :
    π ᵥ* kernel π q = π := by
  funext y
  calc (π ᵥ* kernel π q) y = ∑ x, π x * kernel π q x y := rfl
    _ = ∑ x, π y * kernel π q y x := sum_congr rfl fun x _ => mul_kernel_comm hπ hq x y
    _ = π y := by
      rw [← mul_sum, sum_row_of_mem_rowStochastic (kernel_mem_rowStochastic hπ hq hq1), mul_one]

/-- A move that the proposal makes, and whose reverse it makes too, has a positive probability. -/
theorem kernel_pos (hπ : ∀ x, 0 < π x) (hq : ∀ x y, 0 ≤ q x y) (hq1 : ∀ x, ∑ y, q x y ≤ 1)
    {x y : S} (hxy : 0 < q x y) (hyx : 0 < q y x) : 0 < kernel π q x y := by
  rcases eq_or_ne x y with rfl | h
  · exact hxy.trans_le (le_kernel_self hq hq1 x)
  · rw [kernel_of_ne _ _ h]
    exact mul_pos hxy (lt_min one_pos (div_pos (mul_pos (hπ y) hyx) (mul_pos (hπ x) hxy)))

end ProbabilityTheory.MetropolisHastings
