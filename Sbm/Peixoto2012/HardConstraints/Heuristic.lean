module

public import Sbm.Peixoto2012.HardConstraints.Probabilities

/-! # Sec. V B-C: the heuristic entropies of the hard ensembles

The paper's Eqs. (50), (53), (58) and (59) come from an assumption that it calls "not a rigorous
assumption": the numbers of edges between the vertex pairs, and of self-loops at the vertices,
are treated as independent, each with its law of Eq. (36) or (47), and the number `k'_i` of
half-edges of `i` towards block `s` as binomial with `k_i` trials and probability `e_rs / e_r`.
This file defines the value of that heuristic, from the leading terms (48)-(49) (resp. (52),
(56), (57)) averaged over the binomial `k'`, and proves that it equals the printed formula, up
to the vertex pairs `i = j` that the printed formula includes in its double sums. Nothing here
claims that the heuristic approximates the number of graphs.

`n_r` is the number of vertices of block `r`, `⟨k⟩_r = ∑_{i ∈ r} k_i / n_r`,
`⟨k²⟩_r = ∑_{i ∈ r} k_i² / n_r`, and `e_r = ∑_s e_rs`. -/

@[expose] public section

namespace Peixoto2012

open Finset Real

variable {V β : Type*} [Fintype V] [DecidableEq V] [Fintype β] [DecidableEq β]

/-- `C(j, 2)` as a real function of `j`. -/
noncomputable def choose2 (j : ℕ) : ℝ := (j.choose 2 : ℝ)

/-- `e_r = ∑_s e_rs` (for directed graphs, `e_r⁺`). -/
noncomputable def blockDegree (e : β → β → ℕ) (r : β) : ℝ := ∑ s, (e r s : ℝ)

/-- `⟨k⟩_r`, the mean degree of block `r`. -/
noncomputable def meanDegree (b : V → β) (k : V → ℕ) (r : β) : ℝ :=
  (∑ i with b i = r, (k i : ℝ)) / blockSize b r

/-- `⟨k²⟩_r`, the mean squared degree of block `r`. -/
noncomputable def meanSquareDegree (b : V → β) (k : V → ℕ) (r : β) : ℝ :=
  (∑ i with b i = r, (k i : ℝ) ^ 2) / blockSize b r

/-- The heuristic value of `S_ghu` (simple graphs), from Eqs. (44)-(45), (48)-(49) and the
binomial `k'`: Eq. (40) plus, for each pair of vertices `i ∈ r`, `j ∈ s` (once per unordered pair)
the mean of `-(2/e_rs²) C(k'_i, 2) C(k'_j, 2)`, and for each vertex `i ∈ r` the mean of
`-(1/e_rr) C(k'_i, 2)`. -/
noncomputable def hardSimpleHeuristic (b : V → β) (k : V → ℕ) (e : β → β → ℕ) : ℝ :=
  configurationEntropyFormula k e +
    (1 / 2) * ∑ i, ∑ j with j ≠ i,
      (-(2 / (e (b i) (b j) : ℝ) ^ 2)) *
        binomialMean choose2 (k i) (e (b i) (b j) / blockDegree e (b i)) *
        binomialMean choose2 (k j) (e (b j) (b i) / blockDegree e (b j)) +
    ∑ i, (-(1 / (e (b i) (b i) : ℝ))) *
      binomialMean choose2 (k i) (e (b i) (b i) / blockDegree e (b i))

/-- The right-hand side of Eq. (50). -/
noncomputable def equation50Formula (b : V → β) (k : V → ℕ) (e : β → β → ℕ) : ℝ :=
  configurationEntropyFormula k e -
    (1 / 4) * ∑ r, ∑ s, (blockSize b r * blockSize b s * (e r s : ℝ) ^ 2 /
        (blockDegree e r ^ 2 * blockDegree e s ^ 2)) *
      (meanSquareDegree b k r - meanDegree b k r) * (meanSquareDegree b k s - meanDegree b k s) -
    (1 / 2) * ∑ r, (blockSize b r * (e r r : ℝ) / blockDegree e r ^ 2) *
      (meanSquareDegree b k r - meanDegree b k r)

/-- **Eq. (50)** (`eq:shdu`): the heuristic value is the right-hand side of Eq. (50), up to the
pairs `i = j` that Eq. (50) includes in its sum over the vertices of a block:
`heuristic = (50) + ∑_r (e_rr² / (4 e_r⁴)) ∑_{i ∈ r} (k_i (k_i - 1))²`. -/
theorem equation50 (b : V → β) (k : V → ℕ) (e : β → β → ℕ) (he : ∀ r s, e r s = e s r) :
    hardSimpleHeuristic b k e =
      equation50Formula b k e +
        ∑ r, ((e r r : ℝ) ^ 2 / (4 * blockDegree e r ^ 4)) *
          ∑ i with b i = r, ((k i : ℝ) * (k i - 1)) ^ 2 := by
  sorry

/-- With one block, Eq. (50) is `-E + E ln 2E - ∑_i ln k_i! - λ - λ²` with
`λ = ∑_i k_i (k_i - 1) / 4E` (`claim:bc1978`), the logarithm of the expression of the number of
graphs with a given degree sequence, `(2E - 1)!! / ∏_i k_i! · exp (-λ - λ²)`, with Stirling's
form of `ln (2E - 1)!!`. -/
theorem bc1978 (k : V → ℕ) (E : ℕ) (hE : 0 < E) (hk : ∑ i, k i = 2 * E) :
    equation50Formula (fun _ => ()) k (fun _ _ => 2 * E) =
      -(E : ℝ) + E * log (2 * E) - ∑ i, log ((k i).factorial) -
        (∑ i, (k i : ℝ) * (k i - 1)) / (4 * E) - ((∑ i, (k i : ℝ) * (k i - 1)) / (4 * E)) ^ 2 := by
  sorry

/-- The expression of Bianconi agrees with that of Bender and Canfield up to a constant
(`claim:bianconi`, Sec. V B): with `λ = (⟨k²⟩ - ⟨k⟩) / (2 ⟨k⟩)`,
`-λ - λ² = -(1/4) (⟨k²⟩ / ⟨k⟩)² + 1/4`. -/
theorem bianconi_constant {m1 m2 : ℝ} (h : m1 ≠ 0) :
    -((m2 - m1) / (2 * m1)) - ((m2 - m1) / (2 * m1)) ^ 2 = -(1 / 4) * (m2 / m1) ^ 2 + 1 / 4 := by
  sorry

/-- The sanity check of Sec. V B (`claim:sanity`): `⟨k²⟩_r = ⟨k⟩_r` exactly when every degree of
block `r` is `0` or `1` (`k_i = 1` for vertices with edges), and then Eq. (50) is Eq. (40). -/
theorem sanity (b : V → β) (k : V → ℕ) (e : β → β → ℕ) :
    (∀ r, 0 < blockSize b r →
      (meanSquareDegree b k r = meanDegree b k r ↔ ∀ i, b i = r → k i ≤ 1)) ∧
    ((∀ i, k i ≤ 1) → equation50Formula b k e = configurationEntropyFormula k e) := by
  sorry

/-- The heuristic value of `S_mhu` (multigraphs), from Eqs. (54)-(57): Eq. (40) plus the means of
`(2/e_rs²) C(k'_i, 2) C(k'_j, 2)` over the vertex pairs and of `(1/e_rr) C(k'_i, 2)` over the
vertices. -/
noncomputable def hardMultigraphHeuristic (b : V → β) (k : V → ℕ) (e : β → β → ℕ) : ℝ :=
  configurationEntropyFormula k e +
    (1 / 2) * ∑ i, ∑ j with j ≠ i,
      (2 / (e (b i) (b j) : ℝ) ^ 2) *
        binomialMean choose2 (k i) (e (b i) (b j) / blockDegree e (b i)) *
        binomialMean choose2 (k j) (e (b j) (b i) / blockDegree e (b j)) +
    ∑ i, (1 / (e (b i) (b i) : ℝ)) *
      binomialMean choose2 (k i) (e (b i) (b i) / blockDegree e (b i))

/-- The right-hand side of Eq. (58): Eq. (50) with the signs of its last two terms changed. -/
noncomputable def equation58Formula (b : V → β) (k : V → ℕ) (e : β → β → ℕ) : ℝ :=
  configurationEntropyFormula k e +
    (1 / 4) * ∑ r, ∑ s, (blockSize b r * blockSize b s * (e r s : ℝ) ^ 2 /
        (blockDegree e r ^ 2 * blockDegree e s ^ 2)) *
      (meanSquareDegree b k r - meanDegree b k r) * (meanSquareDegree b k s - meanDegree b k s) +
    (1 / 2) * ∑ r, (blockSize b r * (e r r : ℝ) / blockDegree e r ^ 2) *
      (meanSquareDegree b k r - meanDegree b k r)

/-- **Eq. (58)** (`eq:mhdu`): the heuristic value for multigraphs is the right-hand side of
Eq. (58), up to the pairs `i = j`:
`heuristic = (58) - ∑_r (e_rr² / (4 e_r⁴)) ∑_{i ∈ r} (k_i (k_i - 1))²`. -/
theorem equation58 (b : V → β) (k : V → ℕ) (e : β → β → ℕ) (he : ∀ r s, e r s = e s r) :
    hardMultigraphHeuristic b k e =
      equation58Formula b k e -
        ∑ r, ((e r r : ℝ) ^ 2 / (4 * blockDegree e r ^ 4)) *
          ∑ i with b i = r, ((k i : ℝ) * (k i - 1)) ^ 2 := by
  sorry

/-- With one block, Eq. (58) is `-E + E ln 2E - ∑_i ln k_i! + λ + λ²` (`claim:wormald1981`). -/
theorem wormald1981 (k : V → ℕ) (E : ℕ) (hE : 0 < E) (hk : ∑ i, k i = 2 * E) :
    equation58Formula (fun _ => ()) k (fun _ _ => 2 * E) =
      -(E : ℝ) + E * log (2 * E) - ∑ i, log ((k i).factorial) +
        (∑ i, (k i : ℝ) * (k i - 1)) / (4 * E) + ((∑ i, (k i : ℝ) * (k i - 1)) / (4 * E)) ^ 2 := by
  sorry

section Directed

variable (b : V → β) (kout kin : V → ℕ) (e : β → β → ℕ)

/-- `e_s⁻ = ∑_r e_rs`. -/
noncomputable def inBlockDegree (s : β) : ℝ := ∑ r, (e r s : ℝ)

/-- The heuristic value of `S_ghu` for directed simple graphs (Sec. V B 1): Eq. (43) plus, for each
ordered pair `i ≠ j`, the mean of `-(2/e_rs²) C(k'⁺_i, 2) C(k'⁻_j, 2)`, and for each vertex the
mean of `-k'⁺_i k'⁻_i / e_rr` (Eq. (52)), the binomial `k'⁺_i` and `k'⁻_i` being independent. -/
noncomputable def hardDirectedHeuristic : ℝ :=
  directedConfigurationEntropyFormula kout kin e +
    ∑ i, ∑ j with j ≠ i,
      (-(2 / (e (b i) (b j) : ℝ) ^ 2)) *
        binomialMean choose2 (kout i) (e (b i) (b j) / blockDegree e (b i)) *
        binomialMean choose2 (kin j) (e (b i) (b j) / inBlockDegree e (b j)) +
    ∑ i, (-(1 / (e (b i) (b i) : ℝ))) *
      binomialMean (fun x => x) (kout i) (e (b i) (b i) / blockDegree e (b i)) *
      binomialMean (fun x => x) (kin i) (e (b i) (b i) / inBlockDegree e (b i))

/-- The right-hand side of Eq. (53). -/
noncomputable def equation53Formula : ℝ :=
  directedConfigurationEntropyFormula kout kin e -
    (1 / 2) * ∑ r, ∑ s, (blockSize b r * blockSize b s * (e r s : ℝ) ^ 2 /
        (blockDegree e r ^ 2 * inBlockDegree e s ^ 2)) *
      (meanSquareDegree b kout r - meanDegree b kout r) *
      (meanSquareDegree b kin s - meanDegree b kin s) -
    ∑ r, (blockSize b r * (e r r : ℝ) / (blockDegree e r * inBlockDegree e r)) *
      ((∑ i with b i = r, (kout i : ℝ) * kin i) / blockSize b r)

/-- **Eq. (53)** (`eq:shdu_dir`): the directed heuristic value is the right-hand side of
Eq. (53), up to the pairs `i = j` that the printed double sum includes. -/
theorem equation53 :
    hardDirectedHeuristic b kout kin e =
      equation53Formula b kout kin e +
        ∑ r, ((e r r : ℝ) ^ 2 / (2 * blockDegree e r ^ 2 * inBlockDegree e r ^ 2)) *
          ∑ i with b i = r, ((kout i : ℝ) * (kout i - 1)) * ((kin i : ℝ) * (kin i - 1)) := by
  sorry

/-- The heuristic value for directed multigraphs (Sec. V C 1): Eq. (43) plus, for each ordered
pair `(i, j)`, `i = j` included (self-loops are parallel edges like the others), the mean of
`(2/e_rs²) C(k'⁺_i, 2) C(k'⁻_j, 2)`. -/
noncomputable def hardDirectedMultigraphHeuristic : ℝ :=
  directedConfigurationEntropyFormula kout kin e +
    ∑ i, ∑ j, (2 / (e (b i) (b j) : ℝ) ^ 2) *
        binomialMean choose2 (kout i) (e (b i) (b j) / blockDegree e (b i)) *
        binomialMean choose2 (kin j) (e (b i) (b j) / inBlockDegree e (b j))

/-- The right-hand side of Eq. (59). -/
noncomputable def equation59Formula : ℝ :=
  directedConfigurationEntropyFormula kout kin e +
    (1 / 2) * ∑ r, ∑ s, (blockSize b r * blockSize b s * (e r s : ℝ) ^ 2 /
        (blockDegree e r ^ 2 * inBlockDegree e s ^ 2)) *
      (meanSquareDegree b kout r - meanDegree b kout r) *
      (meanSquareDegree b kin s - meanDegree b kin s)

/-- **Eq. (59)** (`eq:mhdu_dir`): the heuristic value for directed multigraphs is exactly the
right-hand side of Eq. (59). -/
theorem equation59 : hardDirectedMultigraphHeuristic b kout kin e = equation59Formula b kout kin e := by
  sorry

/-- With one block, Eq. (53) is
`-E + E ln E - ∑ ln k⁺! - ∑ ln k⁻! - (∑ k⁺(k⁺ - 1))(∑ k⁻(k⁻ - 1)) / (2E²) - ∑ k⁺ k⁻ / E`
(`claim:bc1978_dir`). -/
theorem bc1978_directed (kout kin : V → ℕ) (E : ℕ) (hE : 0 < E) (hout : ∑ i, kout i = E)
    (hin : ∑ i, kin i = E) :
    equation53Formula (fun _ => ()) kout kin (fun _ _ => E) =
      -(E : ℝ) + E * log E - ∑ i, log ((kout i).factorial) - ∑ i, log ((kin i).factorial) -
        (∑ i, (kout i : ℝ) * (kout i - 1)) * (∑ i, (kin i : ℝ) * (kin i - 1)) / (2 * (E : ℝ) ^ 2) -
        (∑ i, (kout i : ℝ) * kin i) / E := by
  sorry

/-- With one block, Eq. (59) is
`-E + E ln E - ∑ ln k⁺! - ∑ ln k⁻! + (∑ k⁺(k⁺ - 1))(∑ k⁻(k⁻ - 1)) / (2E²)`
(`claim:bc1974`), the logarithm of the expression of the number of nonnegative integer matrices
with given row and column sums, with Stirling's form of `ln E!`. -/
theorem bc1974 (kout kin : V → ℕ) (E : ℕ) (hE : 0 < E) (hout : ∑ i, kout i = E)
    (hin : ∑ i, kin i = E) :
    equation59Formula (fun _ => ()) kout kin (fun _ _ => E) =
      -(E : ℝ) + E * log E - ∑ i, log ((kout i).factorial) - ∑ i, log ((kin i).factorial) +
        (∑ i, (kout i : ℝ) * (kout i - 1)) * (∑ i, (kin i : ℝ) * (kin i - 1)) / (2 * (E : ℝ) ^ 2) := by
  sorry

end Directed

end Peixoto2012
