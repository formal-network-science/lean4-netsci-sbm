module

public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Independence.Basic

/-! # The mean of the Poisson distribution, and sums of independent Poisson variables

For the Poisson distribution `Po(r)` of rate `r`: its mean is `r`, and it takes a positive value
with probability `1 - exp (-r)`. A sum of coordinates of a product of Poisson distributions is
Poisson, of the sum of the rates. -/

@[expose] public section

open MeasureTheory Real
open scoped NNReal Nat

namespace ProbabilityTheory

/-- The terms `n Po(r){n}` sum to `r`. -/
theorem hasSum_mul_natCast_poissonMeasure (r : ℝ≥0) :
    HasSum (fun n : ℕ => exp (-r) * r ^ n / (n)! * n) r := by
  have h := (hasSum_one_poissonMeasure r).mul_left (r : ℝ)
  rw [mul_one] at h
  rw [← hasSum_nat_add_iff' 1]
  simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, mul_zero, sub_zero]
  convert h using 1
  funext n
  rw [Nat.factorial_succ, pow_succ]
  push_cast
  field_simp

/-- The identity of `ℕ`, cast to `ℝ`, is integrable for the Poisson distribution. -/
theorem integrable_natCast_poissonMeasure (r : ℝ≥0) :
    Integrable (fun n : ℕ => (n : ℝ)) (poissonMeasure r) := by
  rw [integrable_poissonMeasure_iff]
  simpa using (hasSum_mul_natCast_poissonMeasure r).summable

/-- The mean of the Poisson distribution of rate `r` is `r`. -/
theorem integral_natCast_poissonMeasure (r : ℝ≥0) :
    ∫ n, (n : ℝ) ∂(poissonMeasure r) = r := by
  rw [integral_poissonMeasure' (integrable_natCast_poissonMeasure r)]
  simpa using (hasSum_mul_natCast_poissonMeasure r).tsum_eq

/-- A Poisson variable of rate `r` is positive with probability `1 - exp (-r)`. -/
theorem poissonMeasure_real_one_le (r : ℝ≥0) :
    (poissonMeasure r).real {n | 1 ≤ n} = 1 - exp (-(r : ℝ)) := by
  have hset : {n : ℕ | 1 ≤ n} = ({0} : Set ℕ)ᶜ := by
    ext n; simp [Nat.one_le_iff_ne_zero]
  rw [hset, measureReal_compl (measurableSet_singleton 0), poissonMeasure_real_singleton]
  simp

/-- The Poisson distribution of rate `0` is the point mass at `0`. -/
theorem poissonMeasure_zero : poissonMeasure 0 = Measure.dirac 0 := by
  ext s hs
  rw [poissonMeasure, Measure.sum_apply _ hs, Measure.dirac_apply' _ hs]
  rw [tsum_eq_single 0]
  · simp
  · intro n hn
    simp [hn]

/-- The sum of the coordinates in `S` of independent Poisson variables of rates `r p` is Poisson of
rate `∑ p ∈ S, r p`. -/
theorem map_sum_pi_poissonMeasure {ι : Type*} [Fintype ι] [DecidableEq ι] (r : ι → ℝ≥0)
    (S : Finset ι) :
    (Measure.pi fun p => poissonMeasure (r p)).map (fun c => ∑ p ∈ S, c p) =
      poissonMeasure (∑ p ∈ S, r p) := by
  set P := Measure.pi fun p => poissonMeasure (r p)
  have hind : iIndepFun (fun p (c : ι → ℕ) => c p) P :=
    iIndepFun_pi (X := fun _ x => x) (fun _ => aemeasurable_id)
  have hlaw : ∀ S : Finset ι,
      HasLaw (fun c : ι → ℕ => ∑ p ∈ S, c p) (poissonMeasure (∑ p ∈ S, r p)) P := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      refine ⟨by fun_prop, ?_⟩
      simp [poissonMeasure_zero, Measure.map_const]
    | insert a S ha ih =>
      have hcoord : HasLaw (fun c : ι → ℕ => c a) (poissonMeasure (r a)) P :=
        ⟨(measurable_pi_apply a).aemeasurable, (measurePreserving_eval _ a).map_eq⟩
      have hindep : IndepFun (∑ p ∈ S, fun c : ι → ℕ => c p) (fun c => c a) P :=
        hind.indepFun_finsetSum_of_notMem (fun _ => measurable_pi_apply _) ha
      have hS : (∑ p ∈ S, fun c : ι → ℕ => c p) = fun c => ∑ p ∈ S, c p := by
        ext c; simp
      rw [hS] at hindep
      have := hindep.hasLaw_add_poissonMeasure ih hcoord
      rw [Finset.sum_insert ha, add_comm (r a)]
      convert this using 1
      ext c
      simp [Finset.sum_insert ha, add_comm]
  exact (hlaw S).map_eq

end ProbabilityTheory
