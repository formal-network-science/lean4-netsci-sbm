module

public import Sbm.Peixoto2012.SimpleGraphs.SoftDegree
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Data.Nat.Factorial.DoubleFactorial

/-! # Sec. V A: configurations

The half-edges form a finite type `S`; the half-edge `s` belongs to the vertex `v s`, so vertex
`i` has degree `k_i = #{s | v s = i}`. A configuration is a pairing `σ` of the half-edges
(`IsPairing`); its block counts are `e_rs = #{s | b (v s) = r ∧ b (v (σ s)) = s}`, the diagonal
counting each internal edge twice, and the multigraph it makes has the matrix
`A_ij = #{s | v s = i ∧ v (σ s) = j}`, with `A_ii` twice the number of self-loops at `i`.

* Eq. (37): the half-edges of block `r` are assigned to blocks in `e_r! / ∏_s e_rs!` ways.
* Eq. (38): two sets of `e_rs` half-edges are paired in `e_rs!` ways, a set of `e_rr` half-edges
  in `(e_rr - 1)!!` ways.
* Eq. (39): the number of configurations with block counts `e`, divided by `∏_i k_i!`.
* Eq. (35) in its exact global form: every simple graph comes from `∏_i k_i!` configurations, so
  the number of simple graphs is that of simple configurations divided by `∏_i k_i!`; multigraphs
  are not equiprobable.
* Eqs. (40)-(43): the entropy of (39) with Stirling's approximation, explicit error bounds, its
  difference with Eq. (18), and the directed configurations. -/

@[expose] public section

namespace Peixoto2012

open Finset Real

variable {S V β : Type*} [Fintype S] [DecidableEq S] [Fintype V] [DecidableEq V] [Fintype β]
  [DecidableEq β]

/-- The degree `k_i = #{s | v s = i}` of vertex `i`. -/
def halfEdgeDegree (v : S → V) (i : V) : ℕ := #{s | v s = i}

/-- The number of configurations whose block counts are `e`. -/
noncomputable def configurationCount (v : S → V) (b : V → β) (e : β → β → ℕ) : ℕ :=
  Nat.card {σ : Equiv.Perm S // IsPairing σ ∧ ∀ r s, classPairCount (b ∘ v) σ r s = e r s}

/-- The matrix of edge counts of the multigraph that the configuration `σ` makes. -/
def configurationMatrix (v : S → V) (σ : Equiv.Perm S) : V → V → ℕ := classPairCount v σ

/-- **Eq. (37)** (`eq:omega_r`): the half-edges of block `r` (a finite type `T` of size `e_r`) are
assigned to the blocks, `e_rs` of them to block `s`, in `e_r! / ∏_s e_rs!` ways. -/
theorem equation37 {T : Type*} [Fintype T] [DecidableEq T] (k : β → ℕ)
    (hk : ∑ s, k s = Fintype.card T) :
    Nat.card {f : T → β // ∀ s, #{t | f t = s} = k s} = Nat.multinomial univ k := by
  sorry

/-- **Eq. (38)** (`eq:pairings`), between two blocks: two sets of `e_rs` half-edges are paired in
`e_rs!` ways. -/
theorem equation38 {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    (h : Fintype.card X = Fintype.card Y) :
    Fintype.card (X ≃ Y) = (Fintype.card X).factorial := by
  sorry

/-- **Eq. (38)** (`eq:pairings`), inside a block: a set of `e_rr` half-edges (`e_rr` even) is
paired in `(e_rr - 1)!!` ways. -/
theorem equation38_diag {T : Type*} [Fintype T] [DecidableEq T] (h : Even (Fintype.card T)) :
    Nat.card {σ : Equiv.Perm T // IsPairing σ} = (Fintype.card T - 1).doubleFactorial := by
  sorry

/-- **Eq. (39)** (`eq:confs`), the count: the configurations with block counts `e` number
`∏_r (e_r! / ∏_s e_rs!) ∏_{r < s} e_rs! ∏_r (e_rr - 1)!!`, when `e` is symmetric with even
diagonal and `e_r = ∑_s e_rs` is the number of half-edges of block `r`. -/
theorem equation39 [LinearOrder β] (v : S → V) (b : V → β) {e : β → β → ℕ}
    (he : IsUndirectedBlockMatrix e) (hrow : ∀ r, ∑ s, e r s = #{x | b (v x) = r}) :
    configurationCount v b e =
      (∏ r, Nat.multinomial univ (e r)) * (∏ r, ∏ s with r < s, (e r s).factorial) *
        ∏ r, (e r r - 1).doubleFactorial := by
  sorry

/-- Eq. (39) as the paper writes it: `Ω = ∏_r Ω_r ∏_{s ≥ r} Ω_rs / ∏_k (k!)^{N_k}`, the number of
configurations divided by `∏_i k_i!`. -/
noncomputable def configurationOmega (v : S → V) (b : V → β) (e : β → β → ℕ) : ℝ :=
  configurationCount v b e / ∏ i, ((halfEdgeDegree v i).factorial : ℝ)

/-- Every simple graph with degrees `k` comes from `∏_i k_i!` configurations
(`claim:config_simple_fiber`, Sec. V). -/
theorem config_simple_fiber (v : S → V) (G : SimpleGraph V)
    (hdeg : ∀ i, Nat.card (G.neighborSet i) = halfEdgeDegree v i) :
    Nat.card {σ : Equiv.Perm S // IsPairing σ ∧ configurationMatrix v σ = simpleAdj G} =
      ∏ i, (halfEdgeDegree v i).factorial := by
  sorry

/-- Rejecting the configurations that are not simple graphs samples the simple graphs uniformly
(`claim:rejection_uniform`, Sec. V): two simple graphs with the same degrees come from equally
many configurations. -/
theorem rejection_uniform (v : S → V) (G G' : SimpleGraph V)
    (hG : ∀ i, Nat.card (G.neighborSet i) = halfEdgeDegree v i)
    (hG' : ∀ i, Nat.card (G'.neighborSet i) = halfEdgeDegree v i) :
    Nat.card {σ : Equiv.Perm S // IsPairing σ ∧ configurationMatrix v σ = simpleAdj G} =
      Nat.card {σ : Equiv.Perm S // IsPairing σ ∧ configurationMatrix v σ = simpleAdj G'} := by
  sorry

/-- **Eq. (35)** (`eq:omega_xi`) for simple graphs, in exact form: the number of simple graphs
with degrees `k` and block counts `e` is the number of configurations with block counts `e`
whose multigraph is simple, divided by `∏_i k_i!`; that is, `Ω^c Ξ` with `Ξ` the fraction of
configurations that are simple graphs. -/
theorem equation35_simple (v : S → V) (b : V → β) (e : β → β → ℕ) :
    (Nat.card {G : SimpleGraph V // (∀ i, Nat.card (G.neighborSet i) = halfEdgeDegree v i) ∧
        ∀ r s, blockEdges b (simpleAdj G) r s = e r s} : ℝ) =
      configurationOmega v b e *
        ((Nat.card {σ : Equiv.Perm S // IsPairing σ ∧
            (∀ r s, classPairCount (b ∘ v) σ r s = e r s) ∧
            ∀ i j, configurationMatrix v σ i j ≤ (if i = j then 0 else 1)} : ℝ) /
          configurationCount v b e) := by
  sorry

/-- Multigraphs are not equiprobable under the configuration model
(`claim:config_multi_not_equi`, Sec. V): with two vertices of degree `2`, the multigraph with a
double edge comes from fewer configurations than the one with a self-loop at each vertex. -/
theorem config_multi_not_equi :
    Nat.card {σ : Equiv.Perm (Fin 4) // IsPairing σ ∧
        configurationMatrix (fun s : Fin 4 => (if s.val < 2 then 0 else 1 : Fin 2)) σ =
          fun i j => if i = j then 0 else 2} ≠
      Nat.card {σ : Equiv.Perm (Fin 4) // IsPairing σ ∧
        configurationMatrix (fun s : Fin 4 => (if s.val < 2 then 0 else 1 : Fin 2)) σ =
          fun i j => if i = j then 2 else 0} := by
  sorry

/-- The configurations that make a multigraph are fewer when it has parallel edges
(`claim:king_mfact`, Sec. V C, after King and Newman): a multigraph with `A_ij` edges between
`i ≠ j` and `A_ii / 2` self-loops at `i` comes from
`∏_i k_i! / (∏_{i < j} A_ij! ∏_i A_ii!!)` configurations. -/
theorem king_mfact [LinearOrder V] (v : S → V) {A : V → V → ℕ} (hA : IsMultigraph A)
    (hk : ∀ i, ∑ j, A i j = halfEdgeDegree v i) :
    Nat.card {σ : Equiv.Perm S // IsPairing σ ∧ configurationMatrix v σ = A} *
        (∏ i, ∏ j with i < j, (A i j).factorial) * ∏ i, (A i i).doubleFactorial =
      ∏ i, (halfEdgeDegree v i).factorial := by
  sorry

open Classical in
/-- **Eq. (35)** (`eq:omega_xi`) for multigraphs, in exact form: the number of multigraphs with
degrees `k` and block counts `e` is `Ω^c Ξ`, with `Ω^c` Eq. (39) and `Ξ` the mean over the
configurations of `∏_{i < j} A_ij! ∏_i A_ii!!`, the correction of Sec. V C. -/
theorem equation35_multigraph [LinearOrder V] (v : S → V) (b : V → β) (e : β → β → ℕ) :
    (Nat.card {A : V → V → ℕ // IsMultigraph A ∧ (∀ i, ∑ j, A i j = halfEdgeDegree v i) ∧
        ∀ r s, blockEdges b A r s = e r s} : ℝ) =
      configurationOmega v b e *
        ((∑ σ ∈ univ.filter (fun σ : Equiv.Perm S =>
            IsPairing σ ∧ ∀ r s, classPairCount (b ∘ v) σ r s = e r s),
            ((∏ i, ∏ j with i < j, (configurationMatrix v σ i j).factorial) *
              ∏ i, (configurationMatrix v σ i i).doubleFactorial : ℝ)) /
          configurationCount v b e) := by
  sorry

/-- The right-hand side of Eq. (40):
`-E - ∑_k N_k ln k! - (1/2) ∑_rs e_rs ln (e_rs / (e_r e_s))`. -/
noncomputable def configurationEntropyFormula (k : V → ℕ) (e : β → β → ℕ) : ℝ :=
  -((∑ r, ∑ s, (e r s : ℝ)) / 2) - ∑ i, log ((k i).factorial) -
    (1 / 2) * ∑ r, ∑ s, (e r s : ℝ) * log (e r s / ((∑ t, (e r t : ℝ)) * ∑ t, (e s t : ℝ)))

/-- **Eq. (40)** (`eq:smdh`): `S_c = ln Ω ≅ -E - ∑_k N_k ln k! - (1/2) ∑_rs e_rs ln (e_rs/(e_r e_s))`
(Stirling's `ln x! ≅ x ln x - x`), within
`∑_r (1 + ln (1 + e_r)) + 3 ∑_rs (1 + ln (1 + e_rs))`. -/
theorem equation40 [LinearOrder β] (v : S → V) (b : V → β) {e : β → β → ℕ}
    (he : IsUndirectedBlockMatrix e) (hrow : ∀ r, ∑ s, e r s = #{x | b (v x) = r}) :
    |log (configurationOmega v b e) - configurationEntropyFormula (halfEdgeDegree v) e| ≤
      ∑ r, (1 + log (1 + ∑ s, (e r s : ℝ))) + 3 * ∑ r, ∑ s, (1 + log (1 + (e r s : ℝ))) := by
  sorry

/-- **Eq. (41)** (`eq:soft_hard_diff`): with the expected degrees equal to the degrees (refined
blocks `(r, k)`, `k ≤ D`), `S_gsu - S_c = 2E + ∑_k N_k ln k! - ∑_κ N_κ κ ln κ`, `S_gsu` being
Eq. (18) and `S_c` Eq. (40). -/
theorem equation41 (b : V → β) (k : V → ℕ) (D : ℕ) (hD : ∀ i, k i ≤ D) (e : β → β → ℕ) :
    softSimpleSparse (fun d : Fin (D + 1) => (d : ℝ))
        (fun a => (#{i | b i = a.1 ∧ k i = (a.2 : ℕ)} : ℝ)) (fun r s => (e r s : ℝ)) -
      configurationEntropyFormula k e =
        2 * ((∑ r, ∑ s, (e r s : ℝ)) / 2) + ∑ i, log ((k i).factorial) -
          ∑ i, (k i : ℝ) * log (k i) := by
  sorry

/-- The difference (41) disappears for large degrees (`claim:diff_vanishes`): when
`∑_i k_i = 2E` it is `∑_i (ln k_i! - (k_i ln k_i - k_i))`, the error of Stirling's
`ln k! ≈ k ln k - k`, which lies in `[0, ∑_i (1 + ln (1 + k_i))]`. -/
theorem diff_vanishes (k : V → ℕ) (e : β → β → ℕ)
    (hE : ∑ i, (k i : ℝ) = ∑ r, ∑ s, (e r s : ℝ)) :
    2 * ((∑ r, ∑ s, (e r s : ℝ)) / 2) + ∑ i, log ((k i).factorial) -
          ∑ i, (k i : ℝ) * log (k i) =
        ∑ i, (log ((k i).factorial) - ((k i : ℝ) * log (k i) - k i)) ∧
      0 ≤ ∑ i, (log ((k i).factorial) - ((k i : ℝ) * log (k i) - k i)) ∧
      ∑ i, (log ((k i).factorial) - ((k i : ℝ) * log (k i) - k i)) ≤
        ∑ i, (1 + log (1 + (k i : ℝ))) := by
  sorry

section Directed

variable {Sout Sin : Type*} [Fintype Sout] [Fintype Sin] [DecidableEq Sout] [DecidableEq Sin]

/-- The number of directed configurations (bijections from the out-half-edges to the
in-half-edges) with block counts `e`. -/
noncomputable def directedConfigurationCount (vout : Sout → V) (vin : Sin → V) (b : V → β)
    (e : β → β → ℕ) : ℕ :=
  Nat.card {f : Sout ≃ Sin // ∀ r s, #{x | b (vout x) = r ∧ b (vin (f x)) = s} = e r s}

/-- **Eq. (42)** (`eq:confs_dir`), the count: the directed configurations with block counts `e`
number `∏_r (e_r⁺! / ∏_s e_rs!) ∏_s (e_s⁻! / ∏_r e_rs!) ∏_rs e_rs!`, the out-half-edges and the
in-half-edges of each block being assigned to blocks (the paper's `∏_r Ω_r`) and then paired
(`Ω_rr = e_rr!`). -/
theorem equation42 (vout : Sout → V) (vin : Sin → V) (b : V → β) {e : β → β → ℕ}
    (hout : ∀ r, ∑ s, e r s = #{x | b (vout x) = r})
    (hin : ∀ s, ∑ r, e r s = #{x | b (vin x) = s}) :
    directedConfigurationCount vout vin b e =
      (∏ r, Nat.multinomial univ (e r)) * (∏ s, Nat.multinomial univ (fun r => e r s)) *
        ∏ r, ∏ s, (e r s).factorial := by
  sorry

/-- The right-hand side of Eq. (43). -/
noncomputable def directedConfigurationEntropyFormula (kout kin : V → ℕ) (e : β → β → ℕ) : ℝ :=
  -(∑ r, ∑ s, (e r s : ℝ)) - ∑ i, log ((kout i).factorial) - ∑ i, log ((kin i).factorial) -
    ∑ r, ∑ s, (e r s : ℝ) * log (e r s / ((∑ t, (e r t : ℝ)) * ∑ t, (e t s : ℝ)))

/-- **Eq. (43)** (`eq:scd`): `S_cd = ln (Ω / ∏ k⁺! ∏ k⁻!) ≅ (43)` within
`∑_r (1 + ln (1 + e_r⁺)) + ∑_s (1 + ln (1 + e_s⁻)) + 2 ∑_rs (1 + ln (1 + e_rs))`. -/
theorem equation43 (vout : Sout → V) (vin : Sin → V) (b : V → β) {e : β → β → ℕ}
    (hout : ∀ r, ∑ s, e r s = #{x | b (vout x) = r})
    (hin : ∀ s, ∑ r, e r s = #{x | b (vin x) = s}) :
    |log (directedConfigurationCount vout vin b e /
          ((∏ i, ((#{x | vout x = i}).factorial : ℝ)) * ∏ i, ((#{x | vin x = i}).factorial : ℝ))) -
        directedConfigurationEntropyFormula (fun i => #{x | vout x = i})
          (fun i => #{x | vin x = i}) e| ≤
      ∑ r, (1 + log (1 + ∑ s, (e r s : ℝ))) + ∑ s, (1 + log (1 + ∑ r, (e r s : ℝ))) +
        2 * ∑ r, ∑ s, (1 + log (1 + (e r s : ℝ))) := by
  sorry

end Directed

end Peixoto2012
