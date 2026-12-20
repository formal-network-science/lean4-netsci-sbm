module

public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Sbm.Peixoto2012.Multigraphs.SoftDegree

/-! # Sec. IV A: the maximum of the multigraph entropy under the constraints

Maximizing the entropy (29) of the soft degree-corrected multigraph ensemble under the constraints
(13)-(14) gives the nonlinear system (30)-(32). -/

@[expose] public section

namespace Peixoto2012

open Finset Real Filter Topology

variable {β K : Type*} [Fintype β] [DecidableEq β] [Fintype K] [DecidableEq K]

/-- Lagrange multipliers for the linear constraints (13)-(14) on symmetric matrices: if the linear
form `h ↦ ∑_{a,c} D_ac h_ac` vanishes on every symmetric `h` whose block sums
`∑_{k,k'} h_(r,k),(s,k')` and row sums `∑_c h_ac` vanish, then it is a combination of these
constraint forms and of the forms `h ↦ h_ac - h_ca`. Evaluated at the matrix units, and with `D`
symmetric, this gives `D_ac = λ_rs + μ_a + μ_c` with `λ` symmetric. -/
private lemma lagr_multipliers (D : β × K → β × K → ℝ) (hD : ∀ a c, D a c = D c a)
    (hker : ∀ h : β × K → β × K → ℝ, (∀ a c, h a c = h c a) →
      (∀ r s, ∑ k, ∑ k', h (r, k) (s, k') = 0) → (∀ a, ∑ c, h a c = 0) →
      ∑ a, ∑ c, D a c * h a c = 0) :
    ∃ (lam : β → β → ℝ) (mu : β × K → ℝ), (∀ r s, lam r s = lam s r) ∧
      ∀ a c, D a c = lam a.1 c.1 + mu a + mu c := by
  let ev : β × K → β × K → ((β × K → β × K → ℝ) →ₗ[ℝ] ℝ) :=
    fun a c => (LinearMap.proj (R := ℝ) (φ := fun _ : β × K => ℝ) c).comp
      (LinearMap.proj (R := ℝ) (φ := fun _ : β × K => β × K → ℝ) a)
  have hev : ∀ a c h, ev a c h = h a c := fun _ _ _ => rfl
  let L : (β × K) × (β × K) ⊕ (β × β) ⊕ (β × K) → ((β × K → β × K → ℝ) →ₗ[ℝ] ℝ) :=
    Sum.elim (fun p => ev p.1 p.2 - ev p.2 p.1)
      (Sum.elim (fun q => ∑ k, ∑ k', ev (q.1, k) (q.2, k')) (fun a => ∑ c, ev a c))
  let F : (β × K → β × K → ℝ) →ₗ[ℝ] ℝ := ∑ a, ∑ c, D a c • ev a c
  have hspan : F ∈ Submodule.span ℝ (Set.range L) := by
    refine mem_span_of_iInf_ker_le_ker fun h hh => ?_
    rw [Submodule.mem_iInf] at hh
    have hL : ∀ j, L j h = 0 := fun j => LinearMap.mem_ker.1 (hh j)
    rw [LinearMap.mem_ker]
    have h1 : ∀ a c, h a c = h c a := fun a c =>
      sub_eq_zero.1 (by simpa [L, hev] using hL (.inl (a, c)))
    have h2 : ∀ r s, ∑ k, ∑ k', h (r, k) (s, k') = 0 := fun r s => by
      simpa [L, hev, LinearMap.sum_apply] using hL (.inr (.inl (r, s)))
    have h3 : ∀ a, ∑ c, h a c = 0 := fun a => by
      simpa [L, hev, LinearMap.sum_apply] using hL (.inr (.inr a))
    simpa [F, hev, LinearMap.sum_apply] using hker h h1 h2 h3
  obtain ⟨coef, hcoef⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hspan
  have hval : ∀ a c, D a c = coef (.inl (a, c)) - coef (.inl (c, a)) +
      coef (.inr (.inl (a.1, c.1))) + coef (.inr (.inr a)) := by
    intro a c
    let E0 : β × K → β × K → ℝ := fun a' c' => if a' = a ∧ c' = c then 1 else 0
    have key := LinearMap.congr_fun hcoef E0
    have hF : F E0 = D a c := by
      simp [F, hev, LinearMap.sum_apply, E0, ite_and, Finset.sum_ite_irrel]
    have hsym : ∀ p : (β × K) × (β × K), L (.inl p) E0 =
        (if p = (a, c) then 1 else 0) - (if p = (c, a) then 1 else 0) := by
      intro p
      simp [L, hev, E0, Prod.ext_iff, and_comm]
    have hblock : ∀ q : β × β, L (.inr (.inl q)) E0 = if q = (a.1, c.1) then 1 else 0 := by
      intro q
      simp [L, hev, E0, LinearMap.sum_apply, Prod.ext_iff, ite_and, Finset.sum_ite_irrel]
    have hrow : ∀ b, L (.inr (.inr b)) E0 = if b = a then 1 else 0 := by
      intro b
      simp [L, hev, E0, LinearMap.sum_apply, ite_and, Finset.sum_ite_irrel]
    rw [← hF, ← key, LinearMap.sum_apply, Fintype.sum_sum_type, Fintype.sum_sum_type]
    simp only [LinearMap.smul_apply, smul_eq_mul, hsym, hblock, hrow, mul_sub, mul_ite, mul_one,
      mul_zero, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    ring
  refine ⟨fun r s => (coef (.inr (.inl (r, s))) + coef (.inr (.inl (s, r)))) / 2,
    fun a => coef (.inr (.inr a)) / 2, fun r s => by ring, fun a c => ?_⟩
  have h1 := hval a c
  have h2 := hval c a
  rw [← hD a c] at h2
  simp only
  linarith

/-- First-order condition along a line: if each `φ_ac` has derivative `D_ac` at `x_ac` and
`t ↦ ∑_{a,c} φ_ac (x_ac + t h_ac)` has a local maximum at `t = 0`, then
`∑_{a,c} D_ac h_ac = 0`. -/
private lemma lagr_deriv_eq_zero {ι : Type*} [Fintype ι] {x : ι → ι → ℝ} (φ : ι → ι → ℝ → ℝ)
    (D : ι → ι → ℝ) (hφ : ∀ a c, HasDerivAt (φ a c) (D a c) (x a c)) (h : ι → ι → ℝ)
    (hloc : ∀ᶠ t in 𝓝 0, ∑ a, ∑ c, φ a c (x a c + t * h a c) ≤ ∑ a, ∑ c, φ a c (x a c)) :
    ∑ a, ∑ c, D a c * h a c = 0 := by
  have hd : HasDerivAt (fun t => ∑ a, ∑ c, φ a c (x a c + t * h a c))
      (∑ a, ∑ c, D a c * h a c) 0 := by
    refine HasDerivAt.fun_sum fun a _ => HasDerivAt.fun_sum fun c _ => ?_
    have hin : HasDerivAt (fun t : ℝ => x a c + t * h a c) (h a c) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (h a c)).const_add (x a c)
    exact (hφ a c).comp_of_eq 0 hin (by simp)
  refine IsLocalMax.hasDerivAt_eq_zero ?_ hd
  filter_upwards [hloc] with t ht
  simpa using ht

/-- **Eqs. (30)-(32)** (`eq:bose`): at a maximizer of the entropy (29) under the constraints
(13)-(14), with every entry positive, there are multipliers with
`x_(r,κ),(s,κ') = n_(r,κ) n_(s,κ') / (exp (λ_rs + μ_(r,κ) + μ_(s,κ')) - 1)`. -/
theorem equation30 {κ : K → ℝ} {n : β × K → ℝ} {e : β → β → ℝ} {x : β × K → β × K → ℝ}
    (hn : ∀ a, 0 < n a) (hx : SoftConstraints κ n e x) (hint : ∀ a c, 0 < x a c)
    (hmax : ∀ y, SoftConstraints κ n e y → (∀ a c, 0 ≤ y a c) →
      softMultigraphEntropy n y ≤ softMultigraphEntropy n x) :
    ∃ (lam : β → β → ℝ) (mu : β × K → ℝ), (∀ r s, lam r s = lam s r) ∧
      ∀ a c, x a c = n a * n c / (exp (lam a.1 c.1 + mu a + mu c) - 1) := by
  have hN : ∀ a c, 0 < n a * n c := fun a c => mul_pos (hn a) (hn c)
  let φ : β × K → β × K → ℝ → ℝ :=
    fun a c t => (n a * n c + t) * binEntropy (n a * n c / (n a * n c + t))
  let D : β × K → β × K → ℝ := fun a c => log (n a * n c + x a c) - log (x a c)
  have hφ : ∀ a c, HasDerivAt (φ a c) (D a c) (x a c) := by
    intro a c
    have hNx : 0 < n a * n c + x a c := add_pos (hN a c) (hint a c)
    have hNne := (hN a c).ne'
    have hxne := (hint a c).ne'
    have h1p : 1 - n a * n c / (n a * n c + x a c) = x a c / (n a * n c + x a c) := by
      field_simp; ring
    have hp0 : n a * n c / (n a * n c + x a c) ≠ 0 := (div_pos (hN a c) hNx).ne'
    have hp1 : n a * n c / (n a * n c + x a c) ≠ 1 := by
      intro h
      have : x a c / (n a * n c + x a c) = 0 := by rw [← h1p, h, sub_self]
      exact (div_pos (hint a c) hNx).ne' this
    have hq := (hasDerivAt_const (x a c) (n a * n c)).div
      ((hasDerivAt_id' (x a c)).const_add (n a * n c)) hNx.ne'
    have h1 := ((hasDerivAt_id' (x a c)).const_add (n a * n c)).mul
      ((hasDerivAt_binEntropy hp0 hp1).comp (x a c) hq)
    refine h1.congr_deriv ?_
    simp only [D, Function.comp_apply, Pi.div_apply, binEntropy_eq_negMulLog_add_negMulLog_one_sub,
      negMulLog_def, h1p, log_div hNne hNx.ne', log_div hxne hNx.ne']
    field_simp
    ring
  have hDsym : ∀ a c, D a c = D c a := by
    intro a c; simp only [D, hx.1 a c, mul_comm (n a) (n c)]
  have hstat : ∀ h : β × K → β × K → ℝ, (∀ a c, h a c = h c a) →
      (∀ r s, ∑ k, ∑ k', h (r, k) (s, k') = 0) → (∀ a, ∑ c, h a c = 0) →
      ∑ a, ∑ c, D a c * h a c = 0 := by
    intro h hs hb hr
    refine lagr_deriv_eq_zero φ D hφ h ?_
    have hbox : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ a c, 0 ≤ x a c + t * h a c := by
      simp only [Filter.eventually_all]
      intro a c
      have hcont : Tendsto (fun t : ℝ => x a c + t * h a c) (𝓝 0) (𝓝 (x a c)) := by
        have : Continuous (fun t : ℝ => x a c + t * h a c) := by fun_prop
        simpa using this.tendsto 0
      filter_upwards [hcont.eventually (Ioi_mem_nhds (hint a c))] with t ht
      exact le_of_lt ht
    filter_upwards [hbox] with t ht
    have hc : SoftConstraints κ n e (fun a c => x a c + t * h a c) := by
      refine ⟨fun a c => show x a c + t * h a c = x c a + t * h c a by rw [hx.1 a c, hs a c],
        fun r s => ?_, fun a => ?_⟩
      · simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hb r s, hx.2.1 r s, mul_zero,
          add_zero]
      · simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hr a, hx.2.2 a, mul_zero, add_zero]
    have := hmax _ hc ht
    simp only [softMultigraphEntropy] at this
    simp only [φ]
    linarith
  obtain ⟨lam, mu, hlam, hD⟩ := lagr_multipliers D hDsym hstat
  refine ⟨lam, mu, hlam, fun a c => ?_⟩
  have hNx : 0 < n a * n c + x a c := add_pos (hN a c) (hint a c)
  have hxne := (hint a c).ne'
  have := (hn a).ne'
  have := (hn c).ne'
  have h1 : (n a * n c + x a c) / x a c - 1 = n a * n c / x a c := by
    field_simp; ring
  rw [← hD a c]
  simp only [D]
  rw [exp_sub, exp_log hNx, exp_log (hint a c), h1]
  field_simp

end Peixoto2012
