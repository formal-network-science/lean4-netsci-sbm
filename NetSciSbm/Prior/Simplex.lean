module

public import NetSciSbm.ForMathlib.MeasureTheory.DirichletFintype
public import NetworkScience.Partition.Basic
public import Mathlib.MeasureTheory.Integral.Pi

/-! # The uniform prior on the propensities of the vertices, block by block

The degree-corrected stochastic block model has a propensity `θ_i ≥ 0` for each vertex, defined up
to one factor per block, which a constraint `∑_{i ∈ r} θ_i = c_r` fixes. Its noninformative prior is
uniform on the product over the blocks of the simplices `{θ ≥ 0, ∑_{i ∈ r} θ_i = c_r}`,

`P(θ | b) = ∏_r (n_r - 1)! / c_r^{n_r - 1} δ(∑_{i ∈ r} θ_i - c_r)`

(Peixoto 2017, Eqs. (50) and (54), with `c_r = n_r` and `c_r = 1`; Zhang and Peixoto 2020,
Eq. (24), with `c_r = 1`). The delta function is read in coordinates: one vertex of each block, its
base, takes `c_r` minus the sum of the others, which are free.

* `IsFree b F`: the vertices with `F` are free, all but one in each nonempty block. The base may be
  the last vertex of each block (`isFree_exists_lt`, `isFree_not_forall_le`) or any other.
* `simplexCoords b F c`: the free coordinates of the product of the simplices, and
  `completeSimplex b F c`, the `θ` that they determine.
* `integral_simplexCoords_prod_pow`: `∫ ∏_i θ_i^{k_i} = ∏_r c_r^{K_r + n_r - 1} ∏_{i ∈ r} k_i! /
  (K_r + n_r - 1)!`, with `K_r = ∑_{i ∈ r} k_i`: a Dirichlet integral for each block.
* `simplexPrior b F c`: the prior, a probability law (`isProbabilityMeasure_simplexPrior`) carried
  by the simplices (`ae_simplexPrior`), with its moments (`integral_prod_pow_simplexPrior`).

The sizes `c_r` are positive for the blocks that hold a vertex, and nonnegative for the others.

T. P. Peixoto, *Nonparametric Bayesian inference of the microcanonical stochastic block model*,
Physical Review E 95, 012317 (2017). L. Zhang and T. P. Peixoto, *Statistical inference of
assortative community structures*, Physical Review Research 2, 043271 (2020). -/

@[expose] public section

open Finset MeasureTheory NetworkScience

namespace NetSciSbm

variable {V β : Type*}

/-- The vertices with `F` are free coordinates of the blocks of `b`: all the vertices of each block
but one, its base. -/
structure IsFree (b : V → β) (F : V → Prop) : Prop where
  /-- Each block that holds a vertex has a base. -/
  exists_base (i : V) : ∃ j, b j = b i ∧ ¬F j
  /-- A block has at most one base. -/
  base_unique {i j : V} (h : b i = b j) (hi : ¬F i) (hj : ¬F j) : i = j

/-- The base of each block may be its last vertex: the free vertices are those with a later one in
their block. -/
theorem isFree_exists_lt [Finite V] [LinearOrder V] (b : V → β) :
    IsFree b fun i => ∃ j, b j = b i ∧ i < j where
  exists_base i := by
    obtain ⟨m, hm, hmax⟩ := (Set.toFinite {j | b j = b i}).exists_maximalFor id _ ⟨i, rfl⟩
    refine ⟨m, hm, ?_⟩
    rintro ⟨j, hj, hlt⟩
    exact absurd (hmax (hj.trans hm) hlt.le) (not_le.2 hlt)
  base_unique {i j} h hi hj := by
    rcases lt_trichotomy i j with hij | hij | hij
    · exact absurd ⟨j, h.symm, hij⟩ hi
    · exact hij
    · exact absurd ⟨i, h, hij⟩ hj

/-- The base of each block may be its last vertex: the free vertices are those that are not the
largest of their block. -/
theorem isFree_not_forall_le [Finite V] [LinearOrder V] (b : V → β) :
    IsFree b fun i => ¬∀ j, b j = b i → j ≤ i := by
  have h : (fun i => ¬∀ j, b j = b i → j ≤ i) = fun i => ∃ j, b j = b i ∧ i < j := by
    funext i
    simp
  rw [h]
  exact isFree_exists_lt b

variable [Fintype V] [DecidableEq β]

section Coordinates

variable (b : V → β) (F : V → Prop) [Fintype {i // F i}]

/-- The free coordinates of the product of the simplices `{θ ≥ 0, ∑_{i ∈ r} θ_i = c_r}`:
nonnegative, with a sum at most `c_r` in block `r`. -/
def simplexCoords (c : β → ℝ) : Set ({i // F i} → ℝ) :=
  {x | (∀ j, 0 ≤ x j) ∧ ∀ r, ∑ j : {i // F i} with b j.1 = r, x j ≤ c r}

/-- The `θ` with the free coordinates `x`: the base of block `r` takes `c_r` minus the sum of the
free coordinates of the block. -/
def completeSimplex [DecidablePred F] (c : β → ℝ) (x : {i // F i} → ℝ) (i : V) : ℝ :=
  if h : F i then x ⟨i, h⟩ else c (b i) - ∑ j : {i // F i} with b j.1 = b i, x j

/-- The free vertices of block `r`. -/
abbrev FreeIn (r : β) : Type _ := {j : {i // F i} // b j.1 = r}

omit [Fintype V] in
/-- A sum over the free coordinates of block `r`. -/
theorem sum_freeIn_coord (r : β) (x : {i // F i} → ℝ) :
    ∑ j : FreeIn b F r, x j.1 = ∑ j : {i // F i} with b j.1 = r, x j :=
  (sum_subtype _ (fun j => by simp) x).symm

/-- A product over the free vertices of block `r`. -/
@[to_additive /-- A sum over the free vertices of block `r`. -/]
theorem prod_freeIn [DecidablePred F] {M : Type*} [CommMonoid M] (r : β) (f : V → M) :
    ∏ j : FreeIn b F r, f j.1.1 = ∏ i with b i = r ∧ F i, f i :=
  prod_bij (fun j _ => j.1.1) (fun j _ => mem_filter.2 ⟨mem_univ _, j.2, j.1.2⟩)
    (fun _ _ _ _ h => Subtype.ext (Subtype.ext h))
    (fun i hi => ⟨⟨⟨i, (mem_filter.1 hi).2.2⟩, (mem_filter.1 hi).2.1⟩, mem_univ _, rfl⟩)
    fun _ _ => rfl

variable {b F}

omit [Fintype {i // F i}] in
/-- A block has at most one base. -/
theorem IsFree.card_base_le_one [DecidablePred F] (hF : IsFree b F) (r : β) :
    #{i | b i = r ∧ ¬F i} ≤ 1 :=
  card_le_one.2 fun _ hi _ hj => hF.base_unique
    ((mem_filter.1 hi).2.1.trans (mem_filter.1 hj).2.1.symm) (mem_filter.1 hi).2.2
    (mem_filter.1 hj).2.2

omit [Fintype {i // F i}] in
/-- A block that holds a vertex has one base. -/
theorem IsFree.card_base_eq_one [DecidablePred F] (hF : IsFree b F) {r : β}
    (hr : blockSize b r ≠ 0) : #{i | b i = r ∧ ¬F i} = 1 := by
  obtain ⟨i, hi⟩ := card_pos.1 (Nat.pos_of_ne_zero hr)
  obtain ⟨j, hj, hjF⟩ := hF.exists_base i
  exact le_antisymm (hF.card_base_le_one r)
    (card_pos.2 ⟨j, mem_filter.2 ⟨mem_univ _, hj.trans (mem_filter.1 hi).2, hjF⟩⟩)

/-- Block `r` has `n_r - 1` free vertices. -/
theorem IsFree.card_freeIn (hF : IsFree b F) (r : β) :
    Fintype.card (FreeIn b F r) = blockSize b r - 1 := by
  classical
  have h1 : Fintype.card (FreeIn b F r) = #{i | b i = r ∧ F i} := by
    rw [Fintype.card_eq_sum_ones, card_eq_sum_ones]
    exact sum_freeIn b F r fun _ => 1
  have h2 : blockSize b r = #{i | b i = r ∧ F i} + #{i | b i = r ∧ ¬F i} := by
    rw [blockSize, ← card_filter_add_card_filter_not F, filter_filter, filter_filter]
  rcases eq_or_ne (blockSize b r) 0 with h0 | h0
  · omega
  · have := hF.card_base_eq_one h0
    omega

/-- Under `completeSimplex`, the values of a block that holds a vertex add up to its size `c_r`. -/
theorem IsFree.sum_completeSimplex [DecidablePred F] (hF : IsFree b F) (c : β → ℝ)
    (x : {i // F i} → ℝ) {r : β} (hr : blockSize b r ≠ 0) :
    ∑ i with b i = r, completeSimplex b F c x i = c r := by
  rw [← sum_filter_add_sum_filter_not _ F, filter_filter, filter_filter,
    ← sum_freeIn b F r (completeSimplex b F c x),
    sum_congr rfl fun i hi => show completeSimplex b F c x i =
        c r - ∑ j : {i // F i} with b j.1 = r, x j by
      obtain ⟨-, rfl, h⟩ := mem_filter.1 hi
      exact dite_eq_right h,
    sum_const, hF.card_base_eq_one hr, one_smul,
    Fintype.sum_congr _ _ fun j : FreeIn b F r =>
      show completeSimplex b F c x j.1.1 = x j.1 from dite_eq_left j.1.2,
    sum_freeIn_coord, add_sub_cancel]

omit [Fintype V] in
/-- The values of `completeSimplex` are nonnegative on the coordinates of the simplices. -/
theorem completeSimplex_nonneg [DecidablePred F] {c : β → ℝ} {x : {i // F i} → ℝ}
    (hx : x ∈ simplexCoords b F c) (i : V) : 0 ≤ completeSimplex b F c x i := by
  unfold completeSimplex
  split_ifs with h
  · exact hx.1 _
  · exact sub_nonneg.2 (hx.2 (b i))

variable (b F)

omit [Fintype V] in
theorem measurable_completeSimplex [DecidablePred F] (c : β → ℝ) :
    Measurable (completeSimplex b F c) := by
  refine Measurable.of_eval fun i => ?_
  by_cases h : F i
  · simp only [completeSimplex, dite_eq_left h]
    exact measurable_pi_apply _
  · simp only [completeSimplex, dite_eq_right h]
    exact measurable_const.sub (Finset.measurable_sum _ fun j _ => measurable_pi_apply j)

end Coordinates

/-! ### The integral over the simplices -/

section Integral

variable [Fintype β] (b : V → β) (F : V → Prop) [Fintype {i // F i}]

/-- The free coordinates of all the vertices, from those of each block. -/
def freeCoordsEquiv : ((r : β) → FreeIn b F r → ℝ) ≃ᵐ ({i // F i} → ℝ) where
  toFun u j := u (b j.1) ⟨j, rfl⟩
  invFun x _ j := x j.1
  left_inv u := by
    funext r ⟨j, hj⟩
    subst hj
    rfl
  right_inv _ := rfl
  measurable_toFun := by
    change Measurable fun (u : (r : β) → FreeIn b F r → ℝ) (j : {i // F i}) => u (b j.1) ⟨j, rfl⟩
    fun_prop
  measurable_invFun := by
    change Measurable fun (x : {i // F i} → ℝ) (r : β) (j : FreeIn b F r) => x j.1
    fun_prop

omit [Fintype V] [DecidableEq β] [Fintype β] [Fintype {i // F i}] in
theorem freeCoordsEquiv_coe (u : (r : β) → FreeIn b F r → ℝ) (r : β) (j : FreeIn b F r) :
    freeCoordsEquiv b F u j.1 = u r j := by
  obtain ⟨j, rfl⟩ := j
  rfl

omit [Fintype V] in
/-- Splitting the free coordinates by block preserves Lebesgue measure. -/
theorem measurePreserving_freeCoordsEquiv :
    MeasurePreserving (freeCoordsEquiv b F) volume volume := by
  refine ⟨(freeCoordsEquiv b F).measurable, (Measure.pi_eq fun s hs => ?_).symm⟩
  rw [Measure.map_apply (freeCoordsEquiv b F).measurable (MeasurableSet.univ_pi hs)]
  have : freeCoordsEquiv b F ⁻¹' Set.univ.pi s =
      Set.univ.pi fun r => Set.univ.pi fun j : FreeIn b F r => s j.1 := by
    ext u
    simp only [Set.mem_preimage, Set.mem_univ_pi]
    exact ⟨fun h r j => freeCoordsEquiv_coe b F u r j ▸ h j.1, fun h j => h (b j.1) ⟨j, rfl⟩⟩
  rw [this, volume_pi, Measure.pi_pi]
  simp only [volume_pi, Measure.pi_pi]
  exact Fintype.prod_fiberwise (fun j : {i // F i} => b j.1) fun j => volume (s j)

omit [Fintype V] [Fintype β] in
/-- The product of the simplices is, block by block, the simplex of the free vertices. -/
theorem preimage_simplexCoords (c : β → ℝ) :
    freeCoordsEquiv b F ⁻¹' simplexCoords b F c =
      Set.univ.pi fun r => lowerSimplex (FreeIn b F r) (c r) := by
  ext u
  have hs : ∀ r, ∑ j : {i // F i} with b j.1 = r, freeCoordsEquiv b F u j = ∑ j, u r j := by
    intro r
    rw [← sum_freeIn_coord]
    exact Fintype.sum_congr _ _ fun j => freeCoordsEquiv_coe b F u r j
  simp only [simplexCoords, lowerSimplex, Set.mem_preimage, Set.mem_univ_pi, Set.mem_ofPred_eq, hs]
  exact ⟨fun h r => ⟨fun j => freeCoordsEquiv_coe b F u r j ▸ h.1 j.1, h.2 r⟩,
    fun h => ⟨fun j => (h (b j.1)).1 ⟨j, rfl⟩, fun r => (h r).2⟩⟩

omit [Fintype V] in
theorem measurableSet_simplexCoords (c : β → ℝ) : MeasurableSet (simplexCoords b F c) := by
  rw [← (freeCoordsEquiv b F).measurableSet_preimage, preimage_simplexCoords]
  exact MeasurableSet.univ_pi fun r => measurableSet_lowerSimplex _ _

variable {b F}

/-- **The Dirichlet integral on the product of the simplices of the blocks**:
`∫ ∏_i θ_i^{k_i} = ∏_r c_r^{K_r + n_r - 1} ∏_{i ∈ r} k_i! / (K_r + n_r - 1)!`, with
`K_r = ∑_{i ∈ r} k_i`, over the free coordinates of the simplices `∑_{i ∈ r} θ_i = c_r`. -/
theorem IsFree.integral_simplexCoords_prod_pow [DecidablePred F] (hF : IsFree b F) {c : β → ℝ}
    (hc : ∀ r, 0 ≤ c r) (hcb : ∀ i, 0 < c (b i)) (k : V → ℕ) :
    ∫ x in simplexCoords b F c, ∏ i, completeSimplex b F c x i ^ k i =
      ∏ r, c r ^ ((∑ i with b i = r, k i) + (blockSize b r - 1)) *
        (∏ i with b i = r, ((k i).factorial : ℝ)) /
          (((∑ i with b i = r, k i) + (blockSize b r - 1)).factorial : ℝ) := by
  -- in the coordinates of each block, `∏_i θ_i^{k_i}` is a product over the blocks
  have hprod : ∀ u : (r : β) → FreeIn b F r → ℝ,
      ∏ i, completeSimplex b F c (freeCoordsEquiv b F u) i ^ k i =
        ∏ r, (∏ j : FreeIn b F r, u r j ^ k j.1.1) *
          (c r - ∑ j, u r j) ^ ∑ i with b i = r ∧ ¬F i, k i := fun u => by
    rw [← Finset.prod_fiberwise univ b]
    refine prod_congr rfl fun r _ => ?_
    rw [← prod_filter_mul_prod_filter_not _ F, filter_filter, filter_filter]
    congr 1
    · rw [← prod_freeIn b F r fun i => completeSimplex b F c (freeCoordsEquiv b F u) i ^ k i]
      refine Fintype.prod_congr _ _ fun j => ?_
      rw [completeSimplex, dite_eq_left j.1.2]
      exact congrArg (· ^ _) (freeCoordsEquiv_coe b F u r j)
    · rw [← prod_pow_eq_pow_sum]
      refine prod_congr rfl fun i hi => ?_
      obtain ⟨-, hir, hi'⟩ := mem_filter.1 hi
      rw [completeSimplex, dite_eq_right hi', hir, ← sum_freeIn_coord]
      exact congrArg (fun t => (c r - t) ^ _)
        (Fintype.sum_congr _ _ fun j => freeCoordsEquiv_coe b F u r j)
  rw [← (measurePreserving_freeCoordsEquiv b F).setIntegral_preimage_emb
    (freeCoordsEquiv b F).measurableEmbedding, preimage_simplexCoords]
  simp_rw [hprod]
  rw [volume_pi, Measure.restrict_pi_pi]
  refine (integral_fintype_prod_eq_prod fun r (y : FreeIn b F r → ℝ) =>
    (∏ j, y j ^ k j.1.1) * (c r - ∑ j, y j) ^ ∑ i with b i = r ∧ ¬F i, k i).trans ?_
  refine prod_congr rfl fun r _ => ?_
  have hsplit : ∑ j : FreeIn b F r, k j.1.1 + ∑ i with b i = r ∧ ¬F i, k i =
      ∑ i with b i = r, k i := by
    rw [sum_freeIn b F r k, ← sum_filter_add_sum_filter_not ({i | b i = r} : Finset V) F,
      filter_filter, filter_filter]
  rcases eq_or_ne (blockSize b r) 0 with h0 | h0
  · -- a block with no vertex has no coordinate
    have hempty : ({i | b i = r} : Finset V) = ∅ := card_eq_zero.1 h0
    have : IsEmpty (FreeIn b F r) := ⟨fun j => by
      have : j.1.1 ∈ ({i | b i = r} : Finset V) := by simp [j.2]
      simp [hempty] at this⟩
    have huniv : lowerSimplex (FreeIn b F r) (c r) = Set.univ := by
      ext y
      simp [lowerSimplex, hc r]
    simp [← filter_filter, hempty, h0, huniv, volume_pi, measureReal_def]
  · obtain ⟨i, hi⟩ := card_pos.1 (Nat.pos_of_ne_zero h0)
    have hcr : 0 < c r := (mem_filter.1 hi).2 ▸ hcb i
    have hfact : (∏ j : FreeIn b F r, ((k j.1.1).factorial : ℝ)) *
        (∑ i with b i = r ∧ ¬F i, k i).factorial = ∏ i with b i = r, ((k i).factorial : ℝ) := by
      obtain ⟨ℓ, hℓ⟩ := card_eq_one.1 (hF.card_base_eq_one h0)
      rw [prod_freeIn b F r fun i => ((k i).factorial : ℝ), hℓ, sum_singleton,
        ← prod_filter_mul_prod_filter_not ({i | b i = r} : Finset V) F, filter_filter,
        filter_filter, hℓ, prod_singleton]
    rw [integral_lowerSimplex_pow_of_fintype _ _ hcr, hF.card_freeIn, hsplit, hfact]

/-- The volume of the free coordinates of the simplices, `∏_r c_r^{n_r - 1} / (n_r - 1)!`. -/
theorem IsFree.volume_real_simplexCoords (hF : IsFree b F) {c : β → ℝ} (hc : ∀ r, 0 ≤ c r)
    (hcb : ∀ i, 0 < c (b i)) :
    volume.real (simplexCoords b F c) =
      ∏ r, c r ^ (blockSize b r - 1) / ((blockSize b r - 1).factorial : ℝ) := by
  classical
  simpa using hF.integral_simplexCoords_prod_pow hc hcb fun _ => 0

end Integral

/-! ### The prior -/

section Prior

variable [Fintype β] (b : V → β) (F : V → Prop) [Fintype {i // F i}] [DecidablePred F]

/-- The uniform law on the product over the blocks of the simplices `{θ ≥ 0, ∑_{i ∈ r} θ_i = c_r}`,
`P(θ | b) = ∏_r (n_r - 1)! / c_r^{n_r - 1} δ(∑_{i ∈ r} θ_i - c_r)`: the density
`∏_r (n_r - 1)! / c_r^{n_r - 1}` in the free coordinates. -/
noncomputable def simplexPrior (c : β → ℝ) : Measure (V → ℝ) :=
  ENNReal.ofReal (∏ r, ((blockSize b r - 1).factorial : ℝ) / c r ^ (blockSize b r - 1)) •
    (volume.restrict (simplexCoords b F c)).map (completeSimplex b F c)

variable {b F}

/-- An integral against the prior, in the free coordinates. -/
theorem integral_simplexPrior {c : β → ℝ} (hc : ∀ r, 0 ≤ c r) {f : (V → ℝ) → ℝ}
    (hf : Continuous f) :
    ∫ θ, f θ ∂(simplexPrior b F c) =
      (∏ r, ((blockSize b r - 1).factorial : ℝ) / c r ^ (blockSize b r - 1)) *
        ∫ x in simplexCoords b F c, f (completeSimplex b F c x) := by
  rw [simplexPrior, integral_smul_measure,
    integral_map (measurable_completeSimplex b F c).aemeasurable hf.aestronglyMeasurable,
    ENNReal.toReal_ofReal (prod_nonneg fun r _ => div_nonneg (by positivity)
      (pow_nonneg (hc r) _)), smul_eq_mul]

/-- **The moments of the prior**: `E ∏_i θ_i^{k_i} = ∏_r c_r^{K_r} (n_r - 1)! ∏_{i ∈ r} k_i! /
(K_r + n_r - 1)!`, with `K_r = ∑_{i ∈ r} k_i`. -/
theorem IsFree.integral_prod_pow_simplexPrior (hF : IsFree b F) {c : β → ℝ} (hc : ∀ r, 0 ≤ c r)
    (hcb : ∀ i, 0 < c (b i)) (k : V → ℕ) :
    ∫ θ, ∏ i, θ i ^ k i ∂(simplexPrior b F c) =
      ∏ r, c r ^ (∑ i with b i = r, k i) * ((blockSize b r - 1).factorial : ℝ) *
        (∏ i with b i = r, ((k i).factorial : ℝ)) /
          (((∑ i with b i = r, k i) + (blockSize b r - 1)).factorial : ℝ) := by
  rw [integral_simplexPrior hc (by fun_prop), hF.integral_simplexCoords_prod_pow hc hcb,
    ← prod_mul_distrib]
  refine prod_congr rfl fun r _ => ?_
  have hne : c r ^ (blockSize b r - 1) ≠ 0 := by
    rcases eq_or_ne (blockSize b r) 0 with h0 | h0
    · simp [h0]
    · obtain ⟨i, hi⟩ := card_pos.1 (Nat.pos_of_ne_zero h0)
      exact pow_ne_zero _ ((mem_filter.1 hi).2 ▸ hcb i).ne'
  rw [pow_add]
  field_simp

/-- The prior is a probability law. -/
theorem IsFree.isProbabilityMeasure_simplexPrior (hF : IsFree b F) {c : β → ℝ}
    (hc : ∀ r, 0 ≤ c r) (hcb : ∀ i, 0 < c (b i)) : IsProbabilityMeasure (simplexPrior b F c) := by
  have h1 : (simplexPrior b F c).real Set.univ = 1 := by
    have h := hF.integral_prod_pow_simplexPrior hc hcb fun _ => 0
    simp only [pow_zero, prod_const_one, integral_const, smul_eq_mul, mul_one, sum_const_zero,
      zero_add, one_mul, Nat.factorial_zero, Nat.cast_one] at h
    rw [h]
    exact prod_eq_one fun r _ => div_self (by positivity)
  refine ⟨?_⟩
  rw [measureReal_def] at h1
  rw [← ENNReal.ofReal_toReal (a := simplexPrior b F c Set.univ) fun h => by simp [h] at h1, h1,
    ENNReal.ofReal_one]

/-- The prior is carried by the product of the simplices: `θ ≥ 0`, and `∑_{i ∈ r} θ_i = c_r` in
every block that holds a vertex. -/
theorem IsFree.ae_simplexPrior (hF : IsFree b F) (c : β → ℝ) :
    ∀ᵐ θ ∂(simplexPrior b F c),
      (∀ i, 0 ≤ θ i) ∧ ∀ r, blockSize b r ≠ 0 → ∑ i with b i = r, θ i = c r := by
  have hmeas : MeasurableSet {θ : V → ℝ |
      (∀ i, 0 ≤ θ i) ∧ ∀ r, blockSize b r ≠ 0 → ∑ i with b i = r, θ i = c r} := by
    simp only [Set.ofPred_and, Set.ofPred_forall]
    exact (MeasurableSet.iInter fun i => measurableSet_le measurable_const
      (measurable_pi_apply i)).inter (MeasurableSet.iInter fun r => MeasurableSet.iInter fun _ =>
        measurableSet_eq_fun (Finset.measurable_sum _ fun i _ => measurable_pi_apply i)
          measurable_const)
  refine Measure.ae_smul_measure ?_ _
  rw [ae_map_iff (measurable_completeSimplex b F c).aemeasurable hmeas]
  filter_upwards [ae_restrict_mem (measurableSet_simplexCoords b F c)] with x hx
  exact ⟨completeSimplex_nonneg hx, fun r hr => hF.sum_completeSimplex c x hr⟩

end Prior

end NetSciSbm
