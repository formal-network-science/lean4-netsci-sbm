module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Probability.Distributions.Beta

/-! # The Dirichlet integral

The integral of `∏ θ_i ^ (α_i - 1)` over the scaled simplex `{θ ≥ 0, ∑ θ = c}`, in the
coordinates other than one (Lebesgue measure on the free coordinates, the remaining coordinate
being `c` minus their sum):

`∫ ∏_{i} θ_i ^ (α_i - 1) = c ^ (∑ α - 1) ⋅ ∏ Γ(α_i) / Γ(∑ α)` (`integral_lowerSimplex_rpow`),

with its form for natural exponents (`integral_lowerSimplex_pow`), its form over any finite index
type with a base point (`integral_lowerSimplex_rpow_of_ne`), and the Dirichlet law
`dirichletMeasure i₀ α` on `ι → ℝ`: a probability measure, concentrated on the simplex, whose
moments are `∫ ∏ θ_i ^ k_i = Γ(∑ α) / Γ(∑ α + ∑ k) ⋅ ∏ Γ(α_i + k_i) / Γ(α_i)`
(`integral_prod_pow_dirichletMeasure`).

The proof is by induction on the number of free coordinates: Fubini on the last one, and the
scaled Beta integral `∫_0^d t^(a-1) (d - t)^(b-1) dt = d^(a+b-1) Γ(a) Γ(b) / Γ(a + b)`. -/

@[expose] public section

open Finset Real

namespace MeasureTheory

variable {ι : Type*} [Fintype ι]

/-- The scaled simplex in the free coordinates: `{x | 0 ≤ x, ∑ x ≤ c}`. -/
def lowerSimplex (ι : Type*) [Fintype ι] (c : ℝ) : Set (ι → ℝ) :=
  {x | (∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ c}

/-- The scaled Beta integral: for `d > 0` and `a, b > 0`,
`∫_0^d t^(a-1) (d - t)^(b-1) dt = d^(a+b-1) Γ(a) Γ(b) / Γ(a + b)`. -/
theorem integral_Ioo_rpow_mul_rpow_sub {a b d : ℝ} (ha : 0 < a) (hb : 0 < b) (hd : 0 < d) :
    ∫ t in Set.Ioo 0 d, t ^ (a - 1) * (d - t) ^ (b - 1) =
      d ^ (a + b - 1) * (Real.Gamma a * Real.Gamma b) / Real.Gamma (a + b) := by
  sorry

/-- **The Dirichlet integral** over the scaled simplex, with the free coordinates indexed by
`Fin m` and the last coordinate `c - ∑ x`. -/
theorem integral_lowerSimplex_rpow (m : ℕ) (α : Fin (m + 1) → ℝ) (hα : ∀ i, 0 < α i) {c : ℝ}
    (hc : 0 < c) :
    ∫ x in lowerSimplex (Fin m) c,
        (∏ i : Fin m, x i ^ (α i.castSucc - 1)) * (c - ∑ i, x i) ^ (α (Fin.last m) - 1) =
      c ^ (∑ i, α i - 1) * (∏ i, Real.Gamma (α i)) / Real.Gamma (∑ i, α i) := by
  sorry

/-- The Dirichlet integral with natural exponents:
`∫ ∏ θ_i ^ k_i = c ^ (K + m) ∏ k_i! / (K + m)!`, `K = ∑ k_i`, over the simplex of total `c` with
`m + 1` coordinates. -/
theorem integral_lowerSimplex_pow (m : ℕ) (k : Fin (m + 1) → ℕ) {c : ℝ} (hc : 0 < c) :
    ∫ x in lowerSimplex (Fin m) c,
        (∏ i : Fin m, x i ^ k i.castSucc) * (c - ∑ i, x i) ^ k (Fin.last m) =
      c ^ (∑ i, k i + m) * (∏ i, ((k i).factorial : ℝ)) / ((∑ i, k i + m).factorial : ℝ) := by
  sorry

/-- The Dirichlet integral over a finite index type `ι`, in the coordinates other than `i₀`. -/
theorem integral_lowerSimplex_rpow_of_ne [DecidableEq ι] (i₀ : ι) (α : ι → ℝ)
    (hα : ∀ i, 0 < α i) {c : ℝ} (hc : 0 < c) :
    ∫ x in lowerSimplex {i // i ≠ i₀} c,
        (∏ j, x j ^ (α j - 1)) * (c - ∑ j, x j) ^ (α i₀ - 1) =
      c ^ (∑ i, α i - 1) * (∏ i, Real.Gamma (α i)) / Real.Gamma (∑ i, α i) := by
  sorry

/-- The point of `ι → ℝ` with coordinates `x` off `i₀` and `c - ∑ x` at `i₀`. -/
def simplexCompletion [DecidableEq ι] (i₀ : ι) (c : ℝ) (x : {i // i ≠ i₀} → ℝ) : ι → ℝ :=
  fun i => if h : i = i₀ then c - ∑ j, x j else x ⟨i, h⟩

/-- The Dirichlet law with parameters `α` on `ι → ℝ`: the image under `simplexCompletion i₀ 1` of
the density `Γ(∑ α) / ∏ Γ(α_i) ⋅ ∏ θ_i ^ (α_i - 1)` on the simplex in the coordinates off `i₀`. -/
noncomputable def dirichletMeasure [DecidableEq ι] (i₀ : ι) (α : ι → ℝ) : Measure (ι → ℝ) :=
  Measure.map (simplexCompletion i₀ 1)
    ((volume.restrict (lowerSimplex {i // i ≠ i₀} 1)).withDensity fun x =>
      ENNReal.ofReal (Real.Gamma (∑ i, α i) / (∏ i, Real.Gamma (α i)) *
        ((∏ j, x j ^ (α j - 1)) * (1 - ∑ j, x j) ^ (α i₀ - 1))))

theorem isProbabilityMeasure_dirichletMeasure [DecidableEq ι] (i₀ : ι) (α : ι → ℝ)
    (hα : ∀ i, 0 < α i) : IsProbabilityMeasure (dirichletMeasure i₀ α) := by
  sorry

/-- The Dirichlet law is concentrated on the simplex. -/
theorem ae_dirichletMeasure_mem_simplex [DecidableEq ι] (i₀ : ι) (α : ι → ℝ) :
    ∀ᵐ θ ∂(dirichletMeasure i₀ α), (∀ i, 0 ≤ θ i) ∧ ∑ i, θ i = 1 := by
  sorry

/-- The moments of the Dirichlet law:
`∫ ∏ θ_i ^ k_i ∂Dir(α) = Γ(∑ α) / Γ(∑ α + ∑ k) ⋅ ∏ Γ(α_i + k_i) / Γ(α_i)`. -/
theorem integral_prod_pow_dirichletMeasure [DecidableEq ι] (i₀ : ι) (α : ι → ℝ)
    (hα : ∀ i, 0 < α i) (k : ι → ℕ) :
    ∫ θ, ∏ i, θ i ^ k i ∂(dirichletMeasure i₀ α) =
      Real.Gamma (∑ i, α i) / Real.Gamma (∑ i, α i + ∑ i, (k i : ℝ)) *
        ∏ i, Real.Gamma (α i + k i) / Real.Gamma (α i) := by
  sorry

end MeasureTheory

end
