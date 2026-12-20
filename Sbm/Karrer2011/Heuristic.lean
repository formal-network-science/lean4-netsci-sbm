module

public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Finset.Max
public import Mathlib.Basic.Real.Basic

/-! # Section III: the local heuristic

The heuristic of the paper, "similar in spirit to the Kernighan–Lin algorithm", for any objective
`f` of the group assignments. A *sweep* starts from an assignment and repeatedly moves a vertex to
another group, choosing at each step, among the vertices not yet moved, the move that gives the
largest objective (the largest increase, or the least decrease), until every vertex has moved; it
returns the best of the assignments it passed through. The heuristic repeats sweeps until one
returns no improvement.

A choice between moves of equal value, or between states of equal objective, is made by
`Classical.choice`: the statements hold for every such choice. -/

@[expose] public section

open Finset

namespace Karrer2011

variable {n K : ℕ}

/-- The best move available at `g` to a vertex outside `moved`: a vertex `v ∉ moved` and a group
`t ≠ g v` that maximize `f (update g v t)`, or none if no such move exists. -/
noncomputable def bestMove (f : (Fin n → Fin K) → ℝ) (g : Fin n → Fin K) (moved : Finset (Fin n)) :
    Option (Fin n × Fin K) := by
  classical
  exact
    if h : ({vt : Fin n × Fin K | vt.1 ∉ moved ∧ vt.2 ≠ g vt.1} : Finset _).Nonempty then
      some (Classical.choose (exists_max_image _ (fun vt => f (Function.update g vt.1 vt.2)) h))
    else none

/-- The state of a sweep after `k` steps: the assignment and the set of vertices moved. -/
noncomputable def sweepState (f : (Fin n → Fin K) → ℝ) (g : Fin n → Fin K) :
    ℕ → (Fin n → Fin K) × Finset (Fin n)
  | 0 => (g, ∅)
  | k + 1 =>
    let st := sweepState f g k
    match bestMove f st.1 st.2 with
    | some vt => (Function.update st.1 vt.1 vt.2, insert vt.1 st.2)
    | none => st

/-- One sweep from `g`: the assignment of largest objective among the states it passes through,
`n` steps (one move of each vertex). -/
noncomputable def sweep (f : (Fin n → Fin K) → ℝ) (g : Fin n → Fin K) : Fin n → Fin K :=
  (sweepState f g (Classical.choose
    (exists_max_image (range (n + 1)) (fun k => f (sweepState f g k).1) (nonempty_range_iff.mpr n.succ_ne_zero)))).1

/-- The result of a sweep has an objective at least that of every state the sweep passes through
in its `n` steps, its start among them. -/
theorem move_le_sweep (f : (Fin n → Fin K) → ℝ) (h : Fin n → Fin K) {k : ℕ} (hk : k ≤ n) :
    f (sweepState f h k).1 ≤ f (sweep f h) :=
  (Classical.choose_spec (exists_max_image (range (n + 1)) (fun k => f (sweepState f h k).1)
    (nonempty_range_iff.mpr n.succ_ne_zero))).2 k (mem_range.mpr (Nat.lt_succ_of_le hk))

/-- A sweep never decreases the objective: its start is the state of index `0`. -/
theorem move_self_le_sweep (f : (Fin n → Fin K) → ℝ) (h : Fin n → Fin K) :
    f h ≤ f (sweep f h) :=
  move_le_sweep f h (Nat.zero_le n)

/-- **Section III** (`karrer2011:kl-heuristic`): a sweep never decreases the objective; the
sweeps, repeated, reach after finitely many iterations, at most the number of assignments, an
assignment whose sweep gives no increase, where the heuristic ends; and the assignment it returns
has an objective at least that of the initial one. -/
theorem sectionIII_heuristic (f : (Fin n → Fin K) → ℝ) (g : Fin n → Fin K) :
    (∀ h, f h ≤ f (sweep f h)) ∧
      ∃ N ≤ Fintype.card (Fin n → Fin K),
        f (sweep f ((sweep f)^[N] g)) ≤ f ((sweep f)^[N] g) ∧ f g ≤ f ((sweep f)^[N] g) := by
  refine ⟨move_self_le_sweep f, ?_⟩
  set C := Fintype.card (Fin n → Fin K)
  have hmono : ∀ N, f g ≤ f ((sweep f)^[N] g) := by
    intro N
    induction N with
    | zero => exact le_rfl
    | succ N ih =>
      rw [Function.iterate_succ_apply']
      exact ih.trans (move_self_le_sweep f _)
  by_contra hcon
  have hlt : ∀ N ≤ C, f ((sweep f)^[N] g) < f ((sweep f)^[N + 1] g) := by
    intro N hN
    rw [Function.iterate_succ_apply']
    by_contra h'
    exact hcon ⟨N, hN, not_lt.mp h', hmono N⟩
  have hF : StrictMono fun k : Fin (C + 1) => f ((sweep f)^[k] g) := by
    rw [Fin.strictMono_iff_lt_succ]
    intro k
    exact hlt k k.isLt.le
  have hinj : Function.Injective fun k : Fin (C + 1) => (sweep f)^[k] g := by
    intro j k hjk
    exact hF.injective (congrArg f hjk)
  have := Fintype.card_le_of_injective _ hinj
  simp only [Fintype.card_fin] at this
  omega

end Karrer2011
