module

public import Sbm.Peixoto2012.Detection.LogLikelihood

/-! # Sec. VI: the cost of a greedy update

The maximization of Eq. (60) moves one vertex at a time to the block where `L` is largest, and
the paper states that "the algorithmic complexity of updating the membership of a single vertex in
such a greedy manner is `O(B(B(L + 1) + ⟨k⟩))`".

The cost model: the algorithm keeps the statistics of the partition (`e_rs`, `e_r`, `n_r` and the
sums `∑_{i ∈ r} k_i^j`, `j ≤ L + 1`) in arrays, which it reads and writes in one step each, reads
the adjacency list of the vertex (its neighbours, with multiplicity, the vertex itself `A_ii`
times), and runs in a state monad that counts steps; each step evaluates a closed-form expression
with a bounded number of arithmetic operations and array accesses (powers are built up by
multiplication, one step each). The change of `L` under a move touches only the pairs of blocks
that meet the old or the new block of the vertex, `O(B)` of them, each a sum of `L + 1` terms, for
each of the `B` candidate blocks; writing the new statistics of the two blocks after the move
takes `O(B + L)` more steps.

* `deltaL_correct`: the change it computes is the change of Eq. (60);
* `greedyMove_spec`: the move it chooses maximizes Eq. (60);
* `greedyMove_cost`: it takes `O(B (B (L + 1) + k_i))` steps. -/

@[expose] public section

namespace Peixoto2012

open Finset Real

/-- A computation that counts its steps. -/
abbrev Costed (α : Type) := StateM ℕ α

/-- One step: a value computed by a bounded number of arithmetic operations. -/
def step {α : Type} (a : α) : Costed α := modify (· + 1) *> pure a

variable {V : Type} [Fintype V] [DecidableEq V] {B : ℕ}

/-- The statistics of a partition into `B` blocks: `e_rs`, `e_r`, `n_r`, and `∑_{i ∈ r} k_i^j`. -/
structure BlockStats (B : ℕ) where
  /-- `e_rs`. -/
  e : Fin B → Fin B → ℝ
  /-- `e_r`. -/
  deg : Fin B → ℝ
  /-- `n_r`. -/
  size : Fin B → ℝ
  /-- `∑_{i ∈ r} k_i^j`. -/
  mom : Fin B → ℕ → ℝ

/-- The statistics of the partition `b` of the multigraph `A`. -/
noncomputable def statsOf (A : V → V → ℕ) (b : V → Fin B) : BlockStats B where
  e r s := blockEdges b A r s
  deg r := partitionBlockDegree A b r
  size r := blockSize b r
  mom r j := ∑ i with b i = r, (matrixDegree A i : ℝ) ^ j

/-- The term of the pair of blocks `(t, u)` in Eq. (60), from the statistics, in `L + 2` steps:
the powers `(e_tu / (e_t e_u))^{l+2}` are built up by multiplication. -/
noncomputable def pairTerm (L : ℕ) (etu et eu nt nu : ℝ) (Mt Mu : ℕ → ℝ) : Costed ℝ := do
  let y ← step (etu / (et * eu), etu * log (etu / (et * eu)))
  let r ← (List.range L).foldlM (fun (acc : ℝ × ℝ) l => step
    (acc.1 * y.1, acc.2 + nt * nu * (acc.1 * y.1) *
      (Mt (l + 2) / nt) * (Mu (l + 2) / nu) / ((l + 1) * (l + 2)))) (y.1, y.2)
  pure r.2

/-- The block counts after moving a vertex with neighbour counts `c` (towards each block, the
vertex itself excluded) and diagonal entry `a = A_ii` from block `r` to block `s ≠ r`. -/
def movedEdges (st : BlockStats B) (r s : Fin B) (c : Fin B → ℝ) (a : ℝ) (t u : Fin B) : ℝ :=
  if t = r ∧ u = r then st.e r r - 2 * c r - a
  else if t = s ∧ u = s then st.e s s + 2 * c s + a
  else if (t = r ∧ u = s) ∨ (t = s ∧ u = r) then st.e r s - c s + c r
  else if t = r then st.e r u - c u
  else if u = r then st.e t r - c t
  else if t = s then st.e s u + c u
  else if u = s then st.e t s + c t
  else st.e t u

/-- The block statistics after moving a vertex from `r` to `s`; `kp j` is the power `k^j` of its
degree `k = kp 1`, read from a table. -/
def movedStats (st : BlockStats B) (r s : Fin B) (c : Fin B → ℝ) (a : ℝ) (kp : ℕ → ℝ) :
    BlockStats B where
  e := movedEdges st r s c a
  deg t := st.deg t - (if t = r then kp 1 else 0) + (if t = s then kp 1 else 0)
  size t := st.size t - (if t = r then 1 else 0) + (if t = s then 1 else 0)
  mom t j := st.mom t j - (if t = r then kp j else 0) + (if t = s then kp j else 0)

/-- The table of the powers `k^j`, `j ≤ L + 1`, built by multiplication in `L + 2` steps. -/
noncomputable def powTable (L : ℕ) (k : ℝ) : Costed (ℕ → ℝ) :=
  (List.range (L + 2)).foldlM (fun tab j =>
    step (Function.update tab j (if j = 0 then 1 else tab (j - 1) * k))) (fun _ => 0)

/-- The pairs of blocks that meet `r` or `s`, each once. -/
def affectedPairs (r s : Fin B) : List (Fin B × Fin B) :=
  (List.finRange B).flatMap fun t =>
    [(r, t), (s, t)] ++ if t ≠ r ∧ t ≠ s then [(t, r), (t, s)] else []

/-- The change of Eq. (60) when a vertex with neighbour counts `c`, diagonal entry `a` and table
of degree powers `kp` moves from `r` to `s`, from the statistics. -/
noncomputable def deltaL (L : ℕ) (st : BlockStats B) (r s : Fin B) (c : Fin B → ℝ) (a : ℝ)
    (kp : ℕ → ℝ) : Costed ℝ :=
  if r = s then pure 0 else
    (affectedPairs r s).foldlM (fun acc x => do
      let st' := movedStats st r s c a kp
      let new ← pairTerm L (st'.e x.1 x.2) (st'.deg x.1) (st'.deg x.2) (st'.size x.1)
        (st'.size x.2) (st'.mom x.1) (st'.mom x.2)
      let old ← pairTerm L (st.e x.1 x.2) (st.deg x.1) (st.deg x.2) (st.size x.1)
        (st.size x.2) (st.mom x.1) (st.mom x.2)
      step (acc + (new - old))) 0

/-- The neighbour counts `c_t` of vertex `i` towards each block, and `a = A_ii`, read from its
adjacency list in one step per entry. -/
noncomputable def neighborCounts (b : V → Fin B) (i : V) (adj : List V) :
    Costed ((Fin B → ℝ) × ℝ) :=
  adj.foldlM (fun acc j => step (if j = i then (acc.1, acc.2 + 1)
    else (Function.update acc.1 (b j) (acc.1 (b j) + 1), acc.2))) (fun _ => 0, 0)

/-- The writes of the new statistics of blocks `r` and `s` after a move: rows and columns `r`, `s`
of `e`, and `e_t`, `n_t`, `∑_{i ∈ t} k_i^j` for `t ∈ {r, s}`, one step each. -/
noncomputable def writeStats (L : ℕ) (st : BlockStats B) (r s : Fin B) (c : Fin B → ℝ) (a : ℝ)
    (kp : ℕ → ℝ) : Costed (BlockStats B) := do
  (List.range (4 * B + 2 * (L + 4))).forM fun _ => modify (· + 1)
  pure (if r = s then st else movedStats st r s c a kp)

/-- The greedy update of vertex `i`: the block that maximizes Eq. (60), staying in its block
unless another one is strictly better, and the statistics of the partition after the move. -/
noncomputable def greedyMove (L : ℕ) (st : BlockStats B) (b : V → Fin B) (i : V) (adj : List V) :
    Costed (Fin B × BlockStats B) := do
  let ca ← neighborCounts b i adj
  let kp ← powTable L adj.length
  let best ← (List.finRange B).foldlM (fun best s => do
    let d ← deltaL L st (b i) s ca.1 ca.2 kp
    step (if best.2 < d then (s, d) else best)) (b i, (0 : ℝ))
  let st' ← writeStats L st (b i) best.1 ca.1 ca.2 kp
  pure (best.1, st')

/-- The change computed from the statistics is the change of Eq. (60). -/
theorem deltaL_correct (A : V → V → ℕ) (hA : IsMultigraph A) (b : V → Fin B) (i : V)
    (adj : List V) (hadj : ∀ j, adj.count j = A i j) (L : ℕ) (s : Fin B) :
    (deltaL L (statsOf A b) (b i) s ((neighborCounts b i adj).run' 0).1
        ((neighborCounts b i adj).run' 0).2 ((powTable L adj.length).run' 0)).run' 0 =
      logLikelihood A (Function.update b i s) L - logLikelihood A b L := by
  sorry

/-- The greedy update moves the vertex to a block that maximizes Eq. (60), and returns the
statistics of the new partition. -/
theorem greedyMove_spec (A : V → V → ℕ) (hA : IsMultigraph A) (b : V → Fin B) (i : V)
    (adj : List V) (hadj : ∀ j, adj.count j = A i j) (L : ℕ) :
    (∀ s, logLikelihood A (Function.update b i s) L ≤
      logLikelihood A (Function.update b i ((greedyMove L (statsOf A b) b i adj).run' 0).1) L) ∧
    ((greedyMove L (statsOf A b) b i adj).run' 0).2 =
      statsOf A (Function.update b i ((greedyMove L (statsOf A b) b i adj).run' 0).1) := by
  sorry

/-- The greedy update of a vertex of degree `k` takes `O(B (B (L + 1) + k))` steps
(`claim:greedy_cost`), with a constant that depends on nothing. -/
theorem greedyMove_cost :
    ∃ C : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V] (B L : ℕ) (st : BlockStats B)
      (b : V → Fin B) (i : V) (adj : List V),
      ((greedyMove L st b i adj).run 0).2 ≤ C * B * (B * (L + 1) + adj.length) := by
  sorry

end Peixoto2012
