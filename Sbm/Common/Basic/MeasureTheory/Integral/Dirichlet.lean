module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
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

/-- The scaled simplex is measurable. -/
theorem measurableSet_lowerSimplex (ι : Type*) [Fintype ι] (c : ℝ) :
    MeasurableSet (lowerSimplex ι c) := by
  simp only [lowerSimplex, Set.ofPred_and, Set.ofPred_forall]
  exact (MeasurableSet.iInter fun i => measurableSet_le measurable_const
    (measurable_pi_apply i)).inter (measurableSet_le (by fun_prop) measurable_const)

/-- On the scaled simplex, the integrand `∏ x_j ^ β_j ⋅ (c - ∑ x) ^ γ` is nonnegative. -/
theorem prod_rpow_mul_rpow_nonneg_of_mem_lowerSimplex {c : ℝ} {x : ι → ℝ}
    (hx : x ∈ lowerSimplex ι c) (β : ι → ℝ) (γ : ℝ) :
    0 ≤ (∏ j, x j ^ β j) * (c - ∑ j, x j) ^ γ :=
  mul_nonneg (Finset.prod_nonneg fun j _ => Real.rpow_nonneg (hx.1 j) _)
    (Real.rpow_nonneg (sub_nonneg.2 hx.2) _)

/-- The scaled Beta integral: for `d > 0` and `a, b > 0`,
`∫_0^d t^(a-1) (d - t)^(b-1) dt = d^(a+b-1) Γ(a) Γ(b) / Γ(a + b)`. -/
theorem integral_Ioo_rpow_mul_rpow_sub {a b d : ℝ} (ha : 0 < a) (hb : 0 < b) (hd : 0 < d) :
    ∫ t in Set.Ioo 0 d, t ^ (a - 1) * (d - t) ^ (b - 1) =
      d ^ (a + b - 1) * (Real.Gamma a * Real.Gamma b) / Real.Gamma (a + b) := by
  have h := Complex.betaIntegral_scaled (a : ℂ) (b : ℂ) hd
  rw [Complex.betaIntegral_eq_Gamma_mul_div _ _ (by simpa) (by simpa),
    intervalIntegral.integral_of_le hd.le, integral_Ioc_eq_integral_Ioo] at h
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal, setIntegral_congr_fun measurableSet_Ioo
    (g := fun x : ℝ => (x : ℂ) ^ ((a : ℂ) - 1) * ((d : ℂ) - x) ^ ((b : ℂ) - 1)), h]
  · rw [← Complex.ofReal_add, Complex.Gamma_ofReal, Complex.Gamma_ofReal, Complex.Gamma_ofReal]
    push_cast
    rw [← Complex.ofReal_one, ← Complex.ofReal_add, ← Complex.ofReal_sub,
      ← Complex.ofReal_cpow hd.le]
    ring
  · intro t ht
    simp only
    push_cast
    rw [Complex.ofReal_cpow ht.1.le, Complex.ofReal_cpow (sub_pos.2 ht.2).le]
    push_cast
    ring_nf

/-- The scaled Beta integral as a lower Lebesgue integral: for `d > 0` and `a, b > 0`,
`∫⁻_0^d t^(a-1) (d - t)^(b-1) dt = d^(a+b-1) Γ(a) Γ(b) / Γ(a + b)`. -/
theorem lintegral_Ioo_rpow_mul_rpow_sub {a b d : ℝ} (ha : 0 < a) (hb : 0 < b) (hd : 0 < d) :
    ∫⁻ t in Set.Ioo 0 d, ENNReal.ofReal (t ^ (a - 1) * (d - t) ^ (b - 1)) =
      ENNReal.ofReal (d ^ (a + b - 1) * (Real.Gamma a * Real.Gamma b) / Real.Gamma (a + b)) := by
  have hpos : 0 < d ^ (a + b - 1) * (Real.Gamma a * Real.Gamma b) / Real.Gamma (a + b) := by
    have := Real.Gamma_pos_of_pos ha
    have := Real.Gamma_pos_of_pos hb
    have := Real.Gamma_pos_of_pos (add_pos ha hb)
    positivity
  have hint : IntegrableOn (fun t => t ^ (a - 1) * (d - t) ^ (b - 1)) (Set.Ioo 0 d) := by
    by_contra h
    have h0 := integral_undef h
    rw [integral_Ioo_rpow_mul_rpow_sub ha hb hd] at h0
    exact hpos.ne' h0
  rw [← integral_Ioo_rpow_mul_rpow_sub ha hb hd, ofReal_integral_eq_lintegral_ofReal hint]
  refine ae_restrict_of_forall_mem measurableSet_Ioo fun t ht => ?_
  have := ht.1
  have := sub_pos.2 ht.2
  positivity

/-- For `c ≠ 0`, the hyperplane `{x | ∑ x = c}` of `ι → ℝ` is a null set. -/
theorem volume_setOf_sum_eq {c : ℝ} (hc : c ≠ 0) :
    volume {x : ι → ℝ | ∑ i, x i = c} = 0 := by
  let L : (ι → ℝ) →ᵃ[ℝ] ℝ := (∑ i, LinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) i).toAffineMap
  let s : AffineSubspace ℝ (ι → ℝ) := AffineSubspace.comap L (AffineSubspace.mk' c ⊥)
  have hs : (s : Set (ι → ℝ)) = {x | ∑ i, x i = c} := by
    ext x
    simp [s, L, AffineSubspace.mem_mk', sub_eq_zero]
  rw [← hs]
  refine Measure.addHaar_affineSubspace _ s fun h => ?_
  have h0 : (0 : ι → ℝ) ∈ s := h ▸ AffineSubspace.mem_top ℝ _ 0
  rw [← SetLike.mem_coe, hs] at h0
  simp only [Set.mem_ofPred_eq, Pi.zero_apply, Finset.sum_const_zero] at h0
  exact hc h0.symm

/-- **The Dirichlet integral** as a lower Lebesgue integral, with the free coordinates indexed by
`Fin m` and the last coordinate `c - ∑ x`. -/
theorem lintegral_lowerSimplex_rpow (m : ℕ) (α : Fin (m + 1) → ℝ) (hα : ∀ i, 0 < α i) {c : ℝ}
    (hc : 0 < c) :
    ∫⁻ x in lowerSimplex (Fin m) c,
        ENNReal.ofReal ((∏ i : Fin m, x i ^ (α i.castSucc - 1)) *
          (c - ∑ i, x i) ^ (α (Fin.last m) - 1)) =
      ENNReal.ofReal (c ^ (∑ i, α i - 1) * (∏ i, Real.Gamma (α i)) / Real.Gamma (∑ i, α i)) := by
  induction m with
  | zero =>
    have hS : lowerSimplex (Fin 0) c = Set.univ := by
      ext x
      simp [lowerSimplex, hc.le]
    have hG : Real.Gamma (α 0) ≠ 0 := (Real.Gamma_pos_of_pos (hα 0)).ne'
    simp [hS, hG, volume_pi]
  | succ m ih =>
    -- `a` and `b` are the exponents of the last free coordinate `t` and of `c - ∑ x`.
    set a := α (Fin.last m).castSucc with ha_def
    set b := α (Fin.last (m + 1)) with hb_def
    have ha : 0 < a := hα _
    have hb : 0 < b := hα _
    -- The parameters of the case `m`: those of the first `m` coordinates, then `a + b`.
    set α' : Fin (m + 1) → ℝ :=
      Fin.snoc (α := fun _ => ℝ) (fun i : Fin m => α i.castSucc.castSucc) (a + b)
    have hα' : ∀ i, 0 < α' i := by
      intro i
      induction i using Fin.lastCases with
      | last => simp [α', add_pos ha hb]
      | cast i => simp [α', hα]
    have key := ih α' hα'
    set S := lowerSimplex (Fin (m + 1)) c
    set Sm := lowerSimplex (Fin m) c
    set G : (Fin (m + 1) → ℝ) → ℝ := fun x => (∏ i : Fin (m + 1), x i ^ (α i.castSucc - 1)) *
      (c - ∑ i, x i) ^ (α (Fin.last (m + 1)) - 1)
    set P : (Fin m → ℝ) → ℝ := fun y => ∏ i : Fin m, y i ^ (α i.castSucc.castSucc - 1)
    have hG : ∀ y t, G (Fin.snoc (α := fun _ => ℝ) y t) =
        P y * (t ^ (a - 1) * (c - ∑ i, y i - t) ^ (b - 1)) := by
      intro y t
      simp only [G, P, Fin.prod_univ_castSucc, Fin.sum_univ_castSucc, Fin.snoc_castSucc,
        Fin.snoc_last, sub_add_eq_sub_sub, ← ha_def, ← hb_def]
      ring
    have hmem : ∀ y t, Fin.snoc (α := fun _ => ℝ) y t ∈ S ↔
        (∀ i, 0 ≤ y i) ∧ 0 ≤ t ∧ ∑ i, y i + t ≤ c := by
      intro y t
      simp [S, lowerSimplex, Fin.forall_fin_succ', Fin.sum_univ_castSucc, and_assoc]
    have hSmeas : MeasurableSet S := measurableSet_lowerSimplex _ _
    have hSmmeas : MeasurableSet Sm := measurableSet_lowerSimplex _ _
    have hPnn : ∀ y ∈ Sm, 0 ≤ P y := fun y hy =>
      Finset.prod_nonneg fun i _ => Real.rpow_nonneg (hy.1 i) _
    -- The integral in the last free coordinate `t`, the first `m` coordinates `y` being fixed.
    have hinner : ∀ y, ∫⁻ t, S.indicator (fun x => ENNReal.ofReal (G x))
        (Fin.snoc (α := fun _ => ℝ) y t) = Sm.indicator (fun y => ENNReal.ofReal (P y) *
          ∫⁻ t in Set.Icc 0 (c - ∑ i, y i),
            ENNReal.ofReal (t ^ (a - 1) * (c - ∑ i, y i - t) ^ (b - 1))) y := by
      intro y
      by_cases hy : y ∈ Sm
      · rw [Set.indicator_of_mem hy, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          ← lintegral_indicator measurableSet_Icc]
        congr 1
        ext t
        by_cases ht : t ∈ Set.Icc 0 (c - ∑ i, y i)
        · rw [Set.indicator_of_mem ht, Set.indicator_of_mem
            ((hmem y t).2 ⟨hy.1, ht.1, by linarith [ht.2]⟩), hG, ENNReal.ofReal_mul (hPnn y hy)]
        · rw [Set.indicator_of_notMem ht, Set.indicator_of_notMem]
          rw [hmem]
          rintro ⟨_, h1, h2⟩
          exact ht ⟨h1, by linarith⟩
      · rw [Set.indicator_of_notMem hy]
        have hS' : ∀ t, Fin.snoc (α := fun _ => ℝ) y t ∉ S := by
          intro t ht
          rw [hmem] at ht
          exact hy ⟨ht.1, by linarith [ht.2.1, ht.2.2]⟩
        simp [Set.indicator_of_notMem (hS' _)]
    have hGmeas : Measurable fun x => ENNReal.ofReal (G x) := by
      simp only [G]
      fun_prop
    have hnull : ∀ᵐ y ∂(volume.restrict Sm), y ∈ Sm ∧ ∑ i, y i ≠ c := by
      have h0 := measure_eq_zero_iff_ae_notMem.1 (volume_setOf_sum_eq (ι := Fin m) hc.ne')
      filter_upwards [ae_restrict_mem hSmmeas, ae_restrict_of_ae h0] with y hy hne
      exact ⟨hy, hne⟩
    calc ∫⁻ x in S, ENNReal.ofReal (G x)
        = ∫⁻ x, S.indicator (fun x => ENNReal.ofReal (G x)) x :=
          (lintegral_indicator hSmeas _).symm
      _ = ∫⁻ y, ∫⁻ t, S.indicator (fun x => ENNReal.ofReal (G x))
            (Fin.snoc (α := fun _ => ℝ) y t) := by
          rw [← (volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) => ℝ)
            (Fin.last m)).symm.lintegral_comp_emb (MeasurableEquiv.measurableEmbedding _),
            Measure.volume_eq_prod]
          refine (lintegral_prod_symm _
            ((hGmeas.indicator hSmeas).comp (MeasurableEquiv.measurable _)).aemeasurable).trans ?_
          simp [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
            Fin.insertNth_last']
      _ = ∫⁻ y in Sm, ENNReal.ofReal (P y) * ∫⁻ t in Set.Icc 0 (c - ∑ i, y i),
            ENNReal.ofReal (t ^ (a - 1) * (c - ∑ i, y i - t) ^ (b - 1)) := by
          simp_rw [hinner]
          exact lintegral_indicator hSmmeas _
      _ = ∫⁻ y in Sm, ENNReal.ofReal ((∏ i : Fin m, y i ^ (α' i.castSucc - 1)) *
            (c - ∑ i, y i) ^ (α' (Fin.last m) - 1)) *
              ENNReal.ofReal (Real.Gamma a * Real.Gamma b / Real.Gamma (a + b)) := by
          refine lintegral_congr_ae ?_
          filter_upwards [hnull] with y hy
          have hd : 0 < c - ∑ i, y i := sub_pos.2 (lt_of_le_of_ne hy.1.2 hy.2)
          rw [Measure.restrict_congr_set Ioo_ae_eq_Icc.symm,
            lintegral_Ioo_rpow_mul_rpow_sub ha hb hd, ← ENNReal.ofReal_mul (hPnn y hy.1),
            ← ENNReal.ofReal_mul]
          · congr 1
            simp only [α', Fin.snoc_castSucc, Fin.snoc_last, P]
            ring
          · exact prod_rpow_mul_rpow_nonneg_of_mem_lowerSimplex hy.1 _ _
      _ = _ := by
          rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, key, ← ENNReal.ofReal_mul]
          · congr 1
            have hsum : ∑ i, α' i = ∑ i, α i := by
              simp only [α', Fin.sum_univ_castSucc (n := m), Fin.snoc_castSucc, Fin.snoc_last,
                Fin.sum_univ_castSucc (n := m + 1), ha_def, hb_def]
              ring
            have hprod : ∏ i, Real.Gamma (α' i) =
                (∏ i : Fin m, Real.Gamma (α i.castSucc.castSucc)) * Real.Gamma (a + b) := by
              simp only [α', Fin.prod_univ_castSucc (n := m), Fin.snoc_castSucc, Fin.snoc_last]
            have hprod2 : ∏ i, Real.Gamma (α i) =
                (∏ i : Fin m, Real.Gamma (α i.castSucc.castSucc)) * Real.Gamma a *
                  Real.Gamma b := by
              simp only [Fin.prod_univ_castSucc (n := m + 1), Fin.prod_univ_castSucc (n := m),
                ha_def, hb_def]
            have hab : Real.Gamma (a + b) ≠ 0 := (Real.Gamma_pos_of_pos (add_pos ha hb)).ne'
            rw [hsum, hprod, hprod2]
            field_simp
          · exact div_nonneg (mul_nonneg (Real.rpow_nonneg hc.le _)
              (Finset.prod_nonneg fun i _ => (Real.Gamma_pos_of_pos (hα' i)).le))
              (Real.Gamma_pos_of_pos (Finset.sum_pos (fun i _ => hα' i) Finset.univ_nonempty)).le

/-- **The Dirichlet integral** over the scaled simplex, with the free coordinates indexed by
`Fin m` and the last coordinate `c - ∑ x`. -/
theorem integral_lowerSimplex_rpow (m : ℕ) (α : Fin (m + 1) → ℝ) (hα : ∀ i, 0 < α i) {c : ℝ}
    (hc : 0 < c) :
    ∫ x in lowerSimplex (Fin m) c,
        (∏ i : Fin m, x i ^ (α i.castSucc - 1)) * (c - ∑ i, x i) ^ (α (Fin.last m) - 1) =
      c ^ (∑ i, α i - 1) * (∏ i, Real.Gamma (α i)) / Real.Gamma (∑ i, α i) := by
  rw [integral_eq_lintegral_of_nonneg_ae, lintegral_lowerSimplex_rpow m α hα hc,
    ENNReal.toReal_ofReal]
  · exact div_nonneg (mul_nonneg (Real.rpow_nonneg hc.le _)
      (Finset.prod_nonneg fun i _ => (Real.Gamma_pos_of_pos (hα i)).le))
      (Real.Gamma_pos_of_pos (Finset.sum_pos (fun i _ => hα i) Finset.univ_nonempty)).le
  · filter_upwards [ae_restrict_mem (measurableSet_lowerSimplex (Fin m) c)] with x hx
    exact prod_rpow_mul_rpow_nonneg_of_mem_lowerSimplex hx _ _
  · exact (by fun_prop : Measurable _).aestronglyMeasurable

/-- The Dirichlet integral with natural exponents:
`∫ ∏ θ_i ^ k_i = c ^ (K + m) ∏ k_i! / (K + m)!`, `K = ∑ k_i`, over the simplex of total `c` with
`m + 1` coordinates. -/
theorem integral_lowerSimplex_pow (m : ℕ) (k : Fin (m + 1) → ℕ) {c : ℝ} (hc : 0 < c) :
    ∫ x in lowerSimplex (Fin m) c,
        (∏ i : Fin m, x i ^ k i.castSucc) * (c - ∑ i, x i) ^ k (Fin.last m) =
      c ^ (∑ i, k i + m) * (∏ i, ((k i).factorial : ℝ)) / ((∑ i, k i + m).factorial : ℝ) := by
  have h := integral_lowerSimplex_rpow m (fun i => (k i : ℝ) + 1) (fun i => by positivity) hc
  have hsum : ∑ i, ((k i : ℝ) + 1) = ((∑ i, k i + m : ℕ) : ℝ) + 1 := by
    push_cast
    rw [Finset.sum_add_distrib]
    simp
    ring
  simp only [add_sub_cancel_right, Real.rpow_natCast, hsum, Real.Gamma_nat_eq_factorial] at h
  exact h

/-- The Dirichlet integral over a finite index type `ι`, in the coordinates other than `i₀`. -/
theorem integral_lowerSimplex_rpow_of_ne [DecidableEq ι] (i₀ : ι) (α : ι → ℝ)
    (hα : ∀ i, 0 < α i) {c : ℝ} (hc : 0 < c) :
    ∫ x in lowerSimplex {i // i ≠ i₀} c,
        (∏ j, x j ^ (α j - 1)) * (c - ∑ j, x j) ^ (α i₀ - 1) =
      c ^ (∑ i, α i - 1) * (∏ i, Real.Gamma (α i)) / Real.Gamma (∑ i, α i) := by
  set n := Fintype.card {i // i ≠ i₀}
  let e : {i // i ≠ i₀} ≃ Fin n := Fintype.equivFin _
  let α' : Fin (n + 1) → ℝ := Fin.snoc (α := fun _ => ℝ) (fun j => α (e.symm j)) (α i₀)
  have hα' : ∀ j, 0 < α' j := by
    intro j
    induction j using Fin.lastCases with
    | last => simp [α', hα]
    | cast j => simp [α', hα]
  let f := MeasurableEquiv.piCongrLeft (fun _ : Fin n => ℝ) e
  have hf : MeasurePreserving f := volume_measurePreserving_piCongrLeft (fun _ => ℝ) e
  have hfx : ∀ x j, f x j = x (e.symm j) := by
    intro x j
    simp [f, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply]
  have hsumf : ∀ x : {i // i ≠ i₀} → ℝ, ∑ j, x (e.symm j) = ∑ i, x i := fun x =>
    e.symm.sum_comp x
  have hpre : f ⁻¹' lowerSimplex (Fin n) c = lowerSimplex {i // i ≠ i₀} c := by
    ext x
    simp only [lowerSimplex, Set.mem_preimage, Set.mem_ofPred_eq, hfx, hsumf]
    rw [e.symm.surjective.forall]
  have hG : ∀ x : {i // i ≠ i₀} → ℝ, (∏ j : Fin n, f x j ^ (α' j.castSucc - 1)) *
      (c - ∑ j, f x j) ^ (α' (Fin.last n) - 1) =
        (∏ j, x j ^ (α j - 1)) * (c - ∑ j, x j) ^ (α i₀ - 1) := by
    intro x
    simp only [α', Fin.snoc_castSucc, Fin.snoc_last, hfx, hsumf]
    rw [e.symm.prod_comp (fun i => x i ^ (α i - 1))]
  have hsum : ∑ j, α' j = ∑ i, α i := by
    simp only [α', Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]
    rw [e.symm.sum_comp (fun i => α i), Fintype.sum_eq_add_sum_subtype_ne _ i₀, add_comm]
  have hprod : ∏ j, Real.Gamma (α' j) = ∏ i, Real.Gamma (α i) := by
    simp only [α', Fin.prod_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]
    rw [e.symm.prod_comp (fun i => Real.Gamma (α i)),
      Fintype.prod_eq_mul_prod_subtype_ne _ i₀, mul_comm]
  simp_rw [← hG, ← hpre]
  rw [hf.setIntegral_preimage_emb f.measurableEmbedding
    (fun y : Fin n → ℝ => (∏ j : Fin n, y j ^ (α' j.castSucc - 1)) *
      (c - ∑ j, y j) ^ (α' (Fin.last n) - 1)),
    integral_lowerSimplex_rpow n α' hα' hc, hsum, hprod]

/-- The integrand of the Dirichlet integral over a finite index type is integrable on the
simplex. -/
theorem integrableOn_lowerSimplex_rpow_of_ne [DecidableEq ι] (i₀ : ι) (α : ι → ℝ)
    (hα : ∀ i, 0 < α i) {c : ℝ} (hc : 0 < c) :
    IntegrableOn (fun x : {i // i ≠ i₀} → ℝ =>
      (∏ j, x j ^ (α j - 1)) * (c - ∑ j, x j) ^ (α i₀ - 1)) (lowerSimplex {i // i ≠ i₀} c) := by
  by_contra h
  have h0 := integral_undef h
  rw [integral_lowerSimplex_rpow_of_ne i₀ α hα hc] at h0
  exact (div_pos (mul_pos (Real.rpow_pos_of_pos hc _)
    (Finset.prod_pos fun i _ => Real.Gamma_pos_of_pos (hα i)))
    (Real.Gamma_pos_of_pos (Finset.sum_pos (fun i _ => hα i) ⟨i₀, Finset.mem_univ _⟩))).ne' h0

/-- The point of `ι → ℝ` with coordinates `x` off `i₀` and `c - ∑ x` at `i₀`. -/
def simplexCompletion [DecidableEq ι] (i₀ : ι) (c : ℝ) (x : {i // i ≠ i₀} → ℝ) : ι → ℝ :=
  fun i => if h : i = i₀ then c - ∑ j, x j else x ⟨i, h⟩

/-- The coordinate `i₀` of `simplexCompletion i₀ c x` is `c - ∑ x`. -/
@[simp]
theorem simplexCompletion_self [DecidableEq ι] (i₀ : ι) (c : ℝ) (x : {i // i ≠ i₀} → ℝ) :
    simplexCompletion i₀ c x i₀ = c - ∑ j, x j :=
  dite_eq_left rfl

/-- The coordinates of `simplexCompletion i₀ c x` off `i₀` are those of `x`. -/
@[simp]
theorem simplexCompletion_coe [DecidableEq ι] (i₀ : ι) (c : ℝ) (x : {i // i ≠ i₀} → ℝ)
    (j : {i // i ≠ i₀}) : simplexCompletion i₀ c x j = x j :=
  dite_eq_right j.2

/-- The coordinates of `simplexCompletion i₀ c x` sum to `c`. -/
theorem sum_simplexCompletion [DecidableEq ι] (i₀ : ι) (c : ℝ) (x : {i // i ≠ i₀} → ℝ) :
    ∑ i, simplexCompletion i₀ c x i = c := by
  rw [Fintype.sum_eq_add_sum_subtype_ne _ i₀]
  simp

/-- `simplexCompletion i₀ c` is measurable. -/
theorem measurable_simplexCompletion [DecidableEq ι] (i₀ : ι) (c : ℝ) :
    Measurable (simplexCompletion i₀ c) := by
  refine Measurable.of_eval fun i => ?_
  by_cases h : i = i₀
  · subst h
    simp only [simplexCompletion_self]
    fun_prop
  · simp only [simplexCompletion, dite_eq_right h]
    exact measurable_pi_apply _

/-- The Dirichlet law with parameters `α` on `ι → ℝ`: the image under `simplexCompletion i₀ 1` of
the density `Γ(∑ α) / ∏ Γ(α_i) ⋅ ∏ θ_i ^ (α_i - 1)` on the simplex in the coordinates off `i₀`. -/
noncomputable def dirichletMeasure [DecidableEq ι] (i₀ : ι) (α : ι → ℝ) : Measure (ι → ℝ) :=
  Measure.map (simplexCompletion i₀ 1)
    ((volume.restrict (lowerSimplex {i // i ≠ i₀} 1)).withDensity fun x =>
      ENNReal.ofReal (Real.Gamma (∑ i, α i) / (∏ i, Real.Gamma (α i)) *
        ((∏ j, x j ^ (α j - 1)) * (1 - ∑ j, x j) ^ (α i₀ - 1))))

theorem isProbabilityMeasure_dirichletMeasure [DecidableEq ι] (i₀ : ι) (α : ι → ℝ)
    (hα : ∀ i, 0 < α i) : IsProbabilityMeasure (dirichletMeasure i₀ α) := by
  constructor
  have hS := measurableSet_lowerSimplex {i // i ≠ i₀} 1
  have hsum : 0 < ∑ i, α i := Finset.sum_pos (fun i _ => hα i) ⟨i₀, Finset.mem_univ _⟩
  have hprod : 0 < ∏ i, Real.Gamma (α i) :=
    Finset.prod_pos fun i _ => Real.Gamma_pos_of_pos (hα i)
  have hC : 0 ≤ Real.Gamma (∑ i, α i) / ∏ i, Real.Gamma (α i) :=
    (div_pos (Real.Gamma_pos_of_pos hsum) hprod).le
  rw [dirichletMeasure, Measure.map_apply (measurable_simplexCompletion i₀ 1) MeasurableSet.univ,
    Set.preimage_univ, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal, integral_const_mul,
    integral_lowerSimplex_rpow_of_ne i₀ α hα one_pos, Real.one_rpow, one_mul]
  · rw [div_mul_div_comm, mul_comm, div_self (mul_ne_zero hprod.ne'
      (Real.Gamma_pos_of_pos hsum).ne'), ENNReal.ofReal_one]
  · exact (integrableOn_lowerSimplex_rpow_of_ne i₀ α hα one_pos).const_mul _
  · filter_upwards [ae_restrict_mem hS] with x hx
    exact mul_nonneg hC (prod_rpow_mul_rpow_nonneg_of_mem_lowerSimplex hx _ _)

/-- The Dirichlet law is concentrated on the simplex. -/
theorem ae_dirichletMeasure_mem_simplex [DecidableEq ι] (i₀ : ι) (α : ι → ℝ) :
    ∀ᵐ θ ∂(dirichletMeasure i₀ α), (∀ i, 0 ≤ θ i) ∧ ∑ i, θ i = 1 := by
  have hmeas : MeasurableSet {θ : ι → ℝ | (∀ i, 0 ≤ θ i) ∧ ∑ i, θ i = 1} := by
    simp only [Set.ofPred_and, Set.ofPred_forall]
    exact (MeasurableSet.iInter fun i => measurableSet_le measurable_const
      (measurable_pi_apply i)).inter (measurableSet_eq_fun (by fun_prop) measurable_const)
  rw [dirichletMeasure, ae_map_iff (measurable_simplexCompletion i₀ 1).aemeasurable hmeas]
  refine (withDensity_absolutelyContinuous _ _).ae_le ?_
  filter_upwards [ae_restrict_mem (measurableSet_lowerSimplex {i // i ≠ i₀} 1)] with x hx
  refine ⟨fun i => ?_, sum_simplexCompletion i₀ 1 x⟩
  by_cases h : i = i₀
  · subst h
    rw [simplexCompletion_self]
    exact sub_nonneg.2 hx.2
  · exact (simplexCompletion_coe i₀ 1 x ⟨i, h⟩).symm ▸ hx.1 _

/-- For `x ≥ 0` and `a > 0`, `x ^ (a - 1) * x ^ k = x ^ (a + k - 1)`, also at `x = 0`. -/
theorem rpow_sub_one_mul_pow {x a : ℝ} (hx : 0 ≤ x) (ha : 0 < a) (k : ℕ) :
    x ^ (a - 1) * x ^ k = x ^ (a + k - 1) := by
  rcases hx.lt_or_eq with hx | rfl
  · rw [← Real.rpow_natCast, ← Real.rpow_add hx]
    ring_nf
  · rcases k.eq_zero_or_pos with rfl | hk
    · simp
    · rw [zero_pow hk.ne', mul_zero, Real.zero_rpow]
      have : (1 : ℝ) ≤ k := by exact_mod_cast hk
      linarith

/-- The moments of the Dirichlet law:
`∫ ∏ θ_i ^ k_i ∂Dir(α) = Γ(∑ α) / Γ(∑ α + ∑ k) ⋅ ∏ Γ(α_i + k_i) / Γ(α_i)`. -/
theorem integral_prod_pow_dirichletMeasure [DecidableEq ι] (i₀ : ι) (α : ι → ℝ)
    (hα : ∀ i, 0 < α i) (k : ι → ℕ) :
    ∫ θ, ∏ i, θ i ^ k i ∂(dirichletMeasure i₀ α) =
      Real.Gamma (∑ i, α i) / Real.Gamma (∑ i, α i + ∑ i, (k i : ℝ)) *
        ∏ i, Real.Gamma (α i + k i) / Real.Gamma (α i) := by
  have hS := measurableSet_lowerSimplex {i // i ≠ i₀} 1
  have hsum : 0 < ∑ i, α i := Finset.sum_pos (fun i _ => hα i) ⟨i₀, Finset.mem_univ _⟩
  have hprod : 0 < ∏ i, Real.Gamma (α i) :=
    Finset.prod_pos fun i _ => Real.Gamma_pos_of_pos (hα i)
  have hC : 0 ≤ Real.Gamma (∑ i, α i) / ∏ i, Real.Gamma (α i) :=
    (div_pos (Real.Gamma_pos_of_pos hsum) hprod).le
  have hαk : ∀ i, 0 < α i + k i := fun i => add_pos_of_pos_of_nonneg (hα i) (Nat.cast_nonneg _)
  rw [dirichletMeasure, integral_map (measurable_simplexCompletion i₀ 1).aemeasurable
    (by fun_prop : Measurable fun θ : ι → ℝ => ∏ i, θ i ^ k i).aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul (by fun_prop)
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  -- On the simplex, the density times `∏ θ_i ^ k_i` is the integrand with parameters `α + k`.
  rw [setIntegral_congr_fun hS (g := fun x : {i // i ≠ i₀} → ℝ =>
    Real.Gamma (∑ i, α i) / (∏ i, Real.Gamma (α i)) *
      ((∏ j, x j ^ ((α j + k j) - 1)) * (1 - ∑ j, x j) ^ ((α i₀ + k i₀) - 1)))]
  · rw [integral_const_mul, integral_lowerSimplex_rpow_of_ne i₀ (fun i => α i + k i) hαk one_pos,
      Real.one_rpow, one_mul, Finset.sum_add_distrib, Finset.prod_div_distrib]
    ring
  · intro x hx
    have hx0 : 0 ≤ 1 - ∑ j, x j := sub_nonneg.2 hx.2
    simp only [smul_eq_mul]
    rw [ENNReal.toReal_ofReal (mul_nonneg hC
        (prod_rpow_mul_rpow_nonneg_of_mem_lowerSimplex hx _ _)),
      Fintype.prod_eq_mul_prod_subtype_ne (fun i => simplexCompletion i₀ 1 x i ^ k i) i₀,
      simplexCompletion_self]
    simp_rw [simplexCompletion_coe, ← rpow_sub_one_mul_pow (hx.1 _) (hα _),
      ← rpow_sub_one_mul_pow hx0 (hα i₀), Finset.prod_mul_distrib]
    ring

end MeasureTheory

end
