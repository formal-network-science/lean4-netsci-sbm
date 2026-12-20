module

public import Mathlib.Probability.ProductMeasure
public import Mathlib.MeasureTheory.Group.Convolution
public import NetworkScience.ForMathlib.Probability.Poisson

/-! # Products of Poisson distributions: currying, regrouping and convolution

Operations on finite products of measures, and what they do to products of Poisson
distributions:

* a product over the pairs `(i, j)`, curried, is the product over `i` of the products over `j`;
  likewise for the restriction of a function on `ι` to the fibers of a map `φ : ι → κ`;
* independent Poisson variables summed over the fibers of `φ` are independent Poisson variables,
  of the summed rates;
* the convolution of two product measures is the product of the convolutions of their factors, so
  that the convolution of two products of Poisson distributions is the product of the Poisson
  distributions of the summed rates. -/

@[expose] public section

open MeasureTheory
open scoped NNReal

namespace MeasureTheory.Measure

variable {ι κ X : Type*} [Fintype ι] [Fintype κ] {mX : MeasurableSpace X}

/-- The product over the pairs `(i, j)` of probability measures `μ i j`, curried, is the product
over `i` of the products over `j`. -/
theorem pi_map_curry (μ : ι → κ → Measure X) [∀ i j, IsProbabilityMeasure (μ i j)] :
    (Measure.pi fun p : ι × κ => μ p.1 p.2).map (MeasurableEquiv.curry ι κ X) =
      Measure.pi fun i => Measure.pi fun j => μ i j := by
  have h := infinitePi_map_curry μ
  rw [infinitePi_eq_pi] at h
  rw [h, infinitePi_eq_pi]
  congr 1
  funext i
  exact infinitePi_eq_pi _

/-- Restricting a function on `ι` to the fibers `{x // φ x = y}` of a map `φ : ι → κ` sends the
product of probability measures `μ x` to the product over `y` of the products over the fiber of
`y`. -/
theorem pi_map_restrict_fiber [DecidableEq κ] (μ : ι → Measure X)
    [∀ x, IsProbabilityMeasure (μ x)] (φ : ι → κ) :
    (Measure.pi μ).map (fun c y (x : {x // φ x = y}) => c x) =
      Measure.pi fun y => Measure.pi fun x : {x // φ x = y} => μ x := by
  set e := Equiv.sigmaFiberEquiv φ
  have hpi : (Measure.pi fun s => μ (e s)).map
      (MeasurableEquiv.piCongrLeft (fun _ => X) e) = Measure.pi μ :=
    pi_map_piCongrLeft e μ
  have hcurry := infinitePi_map_piCurry (X := fun y (_ : {x // φ x = y}) => X)
    (fun y (x : {x // φ x = y}) => μ x)
  rw [infinitePi_eq_pi] at hcurry
  have hinner : (fun y => infinitePi fun x : {x // φ x = y} => μ x) =
      fun y => Measure.pi fun x : {x // φ x = y} => μ x := by
    funext y; exact infinitePi_eq_pi _
  rw [hinner, infinitePi_eq_pi] at hcurry
  rw [← hcurry, ← hpi, map_map (by fun_prop) (by fun_prop)]
  congr 1
  funext c y x
  exact MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ => X) e c ⟨y, x⟩

/-- The convolution of two products of finite measures on an additive monoid is the product of the
convolutions of their factors. -/
theorem pi_conv_pi {M : Type*} [AddMonoid M] [MeasurableSpace M] [MeasurableAdd₂ M]
    (μ ν : ι → Measure M) [∀ i, IsFiniteMeasure (μ i)] [∀ i, IsFiniteMeasure (ν i)] :
    Measure.pi μ ∗ Measure.pi ν = Measure.pi fun i => μ i ∗ ν i := by
  unfold Measure.conv
  rw [← (measurePreserving_arrowProdEquivProdArrow M M ι μ ν).map_eq,
    map_map (by fun_prop) (MeasurableEquiv.measurable _)]
  exact pi_map_pi (f := fun _ (x : M × M) => x.1 + x.2) fun _ => by fun_prop

end MeasureTheory.Measure

namespace ProbabilityTheory

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Independent Poisson variables `c x` of rates `r x`, `x : ι`, summed over the fibers of a map
`φ : ι → κ`, are independent Poisson variables, of the summed rates `∑_{φ x = y} r x`. -/
theorem map_sum_fiberwise_pi_poissonMeasure [DecidableEq κ] (r : ι → ℝ≥0) (φ : ι → κ) :
    (Measure.pi fun x => poissonMeasure (r x)).map (fun c y => ∑ x with φ x = y, c x) =
      Measure.pi fun y => poissonMeasure (∑ x with φ x = y, r x) := by
  classical
  have hsum : ∀ (c : ι → ℕ) y, ∑ x with φ x = y, c x = ∑ x : {x // φ x = y}, c x := fun c y =>
    (Finset.sum_subtype _ (by simp) c)
  have hcomp : (fun (c : ι → ℕ) y => ∑ x with φ x = y, c x) =
      (fun (d : (y : κ) → {x // φ x = y} → ℕ) y => ∑ x, d y x) ∘
        (fun (c : ι → ℕ) y (x : {x // φ x = y}) => c x) := by
    funext c y; exact hsum c y
  rw [hcomp, ← Measure.map_map (measurable_of_countable _) (by fun_prop),
    Measure.pi_map_restrict_fiber, Measure.pi_map_pi fun _ => by fun_prop]
  congr 1
  funext y
  rw [map_sum_pi_poissonMeasure (fun x : {x // φ x = y} => r x) Finset.univ]
  congr 1
  exact (Finset.sum_subtype _ (by simp) r).symm

/-- The convolution of two products of Poisson distributions is the product of the Poisson
distributions of the summed rates. -/
theorem pi_poissonMeasure_conv_pi_poissonMeasure (r₁ r₂ : ι → ℝ≥0) :
    (Measure.pi fun x => poissonMeasure (r₁ x)) ∗ (Measure.pi fun x => poissonMeasure (r₂ x)) =
      Measure.pi fun x => poissonMeasure (r₁ x + r₂ x) := by
  rw [Measure.pi_conv_pi]
  simp_rw [poissonMeasure_conv_poissonMeasure]

end ProbabilityTheory
