module

public import Sbm.Karrer2011.DegreeCorrected

/-! # Section IV: the normalized mutual information, networks of uniform degree, and the benchmarks

The normalized mutual information of two group assignments (Eq. (26)); the agreement of the two
objectives, up to a constant, on networks of uniform degree; and the parameters of the synthetic
benchmarks: expected degrees chosen freely, admissible block parameters, the random and planted
parts (Eqs. (27)–(30)), and the share of planted edges. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset

namespace Karrer2011

variable {n K : ℕ}

/-- `p(X = r, Y = s) = n_rs / n`, the joint distribution of the group `X` of a random vertex in
the assignment `g` and its group `Y` in the assignment `h`. -/
noncomputable def jointDist (g h : Fin n → Fin K) (r s : Fin K) : ℝ :=
  (#{i | g i = r ∧ h i = s} : ℝ) / n

/-- The entropy `H = -∑_r p_r log p_r` of a distribution on `Fin K`. -/
noncomputable def entropy (p : Fin K → ℝ) : ℝ :=
  -∑ r, p r * Real.log (p r)

/-- The normalized mutual information `NMI(X, Y) = 2 MI(X, Y) / (H(X) + H(Y))` of two
assignments, Eq. (26). -/
noncomputable def nmi (g h : Fin n → Fin K) : ℝ :=
  2 * mutualInfo (jointDist g h) /
    (entropy (fun r => ∑ s, jointDist g h r s) + entropy (fun s => ∑ r, jointDist g h r s))

/-- **Equation (26)** (`karrer2011:nmi-identical`): the normalized mutual information of two
identical assignments, up to the names of the groups, is one (when the vertices are not all in one
group, where it is `0 / 0`). -/
theorem equation26_identical {g : Fin n → Fin K} (σ : Equiv.Perm (Fin K))
    (hg : ∃ i j, g i ≠ g j) :
    nmi g (σ ∘ g) = 1 := by
  sorry

/-- **Equation (26)** (`karrer2011:nmi-indep`): the normalized mutual information of two
uncorrelated assignments, `n_rs = n_r n_s / n`, is zero. -/
theorem equation26_independent {g h : Fin n → Fin K}
    (hind : ∀ r s, jointDist g h r s = (∑ t, jointDist g h r t) * ∑ t, jointDist g h t s) :
    nmi g h = 0 := by
  sorry

/-- **Section IV** (`karrer2011:uniform-degree`): on a network in which every vertex has the same
degree `d > 0`, the objectives of the two blockmodels differ by a constant. -/
theorem sectionIV_uniformDegree {A : Fin n → Fin n → ℕ} (hA : IsAdj A) {d : ℕ} (hd : 0 < d)
    (hdeg : ∀ i, degree A i = d) (g : Fin n → Fin K) :
    objectiveDC A g = objectiveNDC A g - 4 * numEdges A * Real.log d := by
  sorry

/-- The expected total degree `∑_i d_i δ_{g_i,r}` of group `r`, for expected degrees `d`. -/
def expectedGroupDegree (d : Fin n → ℝ) (g : Fin n → Fin K) (r : Fin K) : ℝ :=
  ∑ i with g i = r, d i

/-- Block parameters admissible for the expected degrees `d` (Section IV): nonnegative,
symmetric, with `∑_s ω_rs = κ_r`. -/
def Admissible (d : Fin n → ℝ) (g : Fin n → Fin K) (ω : Fin K → Fin K → ℝ) : Prop :=
  (∀ r s, 0 ≤ ω r s) ∧ (∀ r s, ω r s = ω s r) ∧ ∀ r, ∑ s, ω r s = expectedGroupDegree d g r

/-- **Section IV** (`karrer2011:admissible-omega`): the expected degrees `d` can be chosen freely:
with `θ_i = d_i / κ_{g_i}` as in Eq. (18), which satisfies the constraint (15), and any admissible
`ω`, the expected degree of every vertex `i` is `d_i`. -/
theorem sectionIV_admissible {d : Fin n → ℝ} (hd : ∀ i, 0 ≤ d i) {g : Fin n → Fin K}
    (hκ : ∀ r, 0 < expectedGroupDegree d g r) {ω : Fin K → Fin K → ℝ} (hω : Admissible d g ω) :
    (∀ r, ∑ i with g i = r, d i / expectedGroupDegree d g (g i) = 1) ∧
      ∀ i, ∑ j, ∫ A, (A i j : ℝ) ∂(sbmDC (fun i => d i / expectedGroupDegree d g (g i)) ω g) =
        d i := by
  sorry

/-- **Section IV** (`karrer2011:theta-fixed`): the expected degrees fix `θ` through Eq. (18): if `θ`
satisfies the constraint (15) and the degree-corrected blockmodel with `θ` and `ω` has the expected
degrees `d`, then `θ_i = d_i / κ_{g_i}`. -/
theorem sectionIV_thetaFixed {d : Fin n → ℝ} {g : Fin n → Fin K}
    (hκ : ∀ r, 0 < expectedGroupDegree d g r) {θ : Fin n → ℝ} (hθ : ∀ i, 0 ≤ θ i)
    (hsum : ∀ r, ∑ i with g i = r, θ i = 1) {ω : Fin K → Fin K → ℝ}
    (hsym : ∀ r s, ω r s = ω s r) (hω : ∀ r s, 0 ≤ ω r s)
    (hdeg : ∀ i, ∑ j, ∫ A, (A i j : ℝ) ∂(sbmDC θ ω g) = d i) (i : Fin n) :
    θ i = d i / expectedGroupDegree d g (g i) := by
  sorry

/-- `ω^random_rs = κ_r κ_s / 2m`, with `2m = ∑_i d_i` (Section IV). -/
noncomputable def omegaRandom (d : Fin n → ℝ) (g : Fin n → Fin K) (r s : Fin K) : ℝ :=
  expectedGroupDegree d g r * expectedGroupDegree d g s / ∑ i, d i

/-- **Section IV** (`karrer2011:omega-random`): `ω^random` is the expected number of edge ends
between groups `r` and `s` in the random graph with expected degrees `d` (Chung–Lu: `A_ij` of mean
`d_i d_j / 2m`), and it is admissible. -/
theorem sectionIV_omegaRandom {d : Fin n → ℝ} (hd : ∀ i, 0 ≤ d i) (hm : 0 < ∑ i, d i)
    (g : Fin n → Fin K) :
    (∀ r s, (∑ i, ∑ j, if g i = r ∧ g j = s then d i * d j / ∑ k, d k else 0) =
      omegaRandom d g r s) ∧ Admissible d g (omegaRandom d g) := by
  sorry

/-- **Equation (27)** (`karrer2011:eq:27`): a mixture `λ ω^planted + (1 - λ) ω^random`,
`0 ≤ λ ≤ 1`, of admissible parameters is admissible. -/
theorem equation27 {d : Fin n → ℝ} {g : Fin n → Fin K} {ωp ωr : Fin K → Fin K → ℝ}
    (hp : Admissible d g ωp) (hr : Admissible d g ωr) {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) :
    Admissible d g (fun r s => lam * ωp r s + (1 - lam) * ωr r s) := by
  sorry

/-- The diagonal planted structure of Eq. (28): `ω^planted_rs = κ_r` if `r = s`, else `0`. -/
def omegaDiag (d : Fin n → ℝ) (g : Fin n → Fin K) (r s : Fin K) : ℝ :=
  if r = s then expectedGroupDegree d g r else 0

/-- **Equation (28)** (`karrer2011:eq:diag`): the diagonal planted structure is admissible; at
`λ = 1` no edge is placed between communities; at `λ = 0` the edges are placed at random given the
expected degrees: `⟨A_ij⟩ = d_i d_j / 2m`. -/
theorem equation28 {d : Fin n → ℝ} (hd : ∀ i, 0 ≤ d i) {g : Fin n → Fin K}
    (hκ : ∀ r, 0 < expectedGroupDegree d g r) :
    Admissible d g (omegaDiag d g) ∧
      sbmDC (fun i => d i / expectedGroupDegree d g (g i)) (omegaDiag d g) g
          {A | ∃ i j, g i ≠ g j ∧ A i j ≠ 0} = 0 ∧
      ∀ i j, ∫ A, (A i j : ℝ) ∂(sbmDC (fun i => d i / expectedGroupDegree d g (g i))
          (omegaRandom d g) g) = d i * d j / ∑ k, d k := by
  sorry

/-- The core-periphery planted structure of Eq. (29), for two groups. -/
def omegaCorePeriphery (κ₁ κ₂ : ℝ) : Fin 2 → Fin 2 → ℝ :=
  ![![κ₁ - κ₂, κ₂], ![κ₂, 0]]

/-- **Equation (29)** (`karrer2011:eq:cp`): the core-periphery structure is admissible exactly when
`κ₁ ≥ κ₂`; at `λ = 1` the expected share of the edges that lie inside the groups is
`(κ₁ - κ₂) / (κ₁ + κ₂)`, small, an approximately bipartite network, when `κ₁ ≃ κ₂`. The share is that
of the expected edge ends `∑_ij ⟨A_ij⟩` with `g_i = g_j` among all of them. -/
theorem equation29 {d : Fin n → ℝ} (hd : ∀ i, 0 ≤ d i) (g : Fin n → Fin 2) :
    let κ := expectedGroupDegree d g
    (Admissible d g (omegaCorePeriphery (κ 0) (κ 1)) ↔ κ 1 ≤ κ 0) ∧
      (0 < κ 1 → κ 1 ≤ κ 0 →
        (∑ i, ∑ j, if g i = g j then ∫ A, (A i j : ℝ) ∂(sbmDC (fun i => d i / κ (g i))
            (omegaCorePeriphery (κ 0) (κ 1)) g) else 0) /
          (∑ i, ∑ j, ∫ A, (A i j : ℝ) ∂(sbmDC (fun i => d i / κ (g i))
            (omegaCorePeriphery (κ 0) (κ 1)) g)) =
          (κ 0 - κ 1) / (κ 0 + κ 1)) := by
  sorry

/-- The hierarchical planted structure of Eq. (30), for three groups. -/
def omegaHierarchical (κ₁ κ₂ κ₃ a : ℝ) : Fin 3 → Fin 3 → ℝ :=
  ![![κ₁ - a, a, 0], ![a, κ₂ - a, 0], ![0, 0, κ₃]]

/-- **Equation (30)** (`karrer2011:eq:hierarch`): the hierarchical structure is admissible when
`0 ≤ A ≤ min(κ₁, κ₂)`. -/
theorem equation30 {d : Fin n → ℝ} (hd : ∀ i, 0 ≤ d i) (g : Fin n → Fin 3) {a : ℝ} (ha : 0 ≤ a)
    (ha' : a ≤ min (expectedGroupDegree d g 0) (expectedGroupDegree d g 1)) :
    Admissible d g (omegaHierarchical (expectedGroupDegree d g 0) (expectedGroupDegree d g 1)
      (expectedGroupDegree d g 2) a) := by
  sorry

/-- **Section IV** (`karrer2011:mixture-fraction`): in the mixture `λ ω^planted + (1 - λ) ω^random`
of admissible parameters, the edges are the superposition of independent planted and random edges,
and the expected number of planted edges at each vertex is `λ` times its expected degree `d_i`, so
the expected share of planted edges, at each vertex and in all, is `λ`. -/
theorem sectionIV_mixtureFraction {d : Fin n → ℝ} (hd : ∀ i, 0 ≤ d i) {g : Fin n → Fin K}
    (hκ : ∀ r, 0 < expectedGroupDegree d g r) {ωp ωr : Fin K → Fin K → ℝ}
    (hp : Admissible d g ωp) (hr : Admissible d g ωr) {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) :
    let θ := fun i => d i / expectedGroupDegree d g (g i)
    (sbmDC θ (fun r s => lam * ωp r s) g) ∗ (sbmDC θ (fun r s => (1 - lam) * ωr r s) g) =
        sbmDC θ (fun r s => lam * ωp r s + (1 - lam) * ωr r s) g ∧
      ∀ i, ∑ j, ∫ A, (A i j : ℝ) ∂(sbmDC θ (fun r s => lam * ωp r s) g) = lam * d i := by
  sorry

end Karrer2011
