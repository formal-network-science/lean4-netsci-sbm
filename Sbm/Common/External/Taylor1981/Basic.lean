module

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Logic.Relation

/-! # Taylor (1981): realizations of a degree sequence are connected by switchings

R. Taylor, *Constrained switchings in graphs*, in Combinatorial Mathematics VIII
(K. L. McAvaney, ed.), Lecture Notes in Mathematics 884, Springer, 1981, pp. 314-336.

A switching replaces two edges `uv` and `xy` of a simple graph, on four distinct vertices, by
`uy` and `xv`, when these are not edges; it keeps every degree. Any two simple graphs on the same
vertices with the same degrees are joined by a sequence of switchings. -/

@[expose] public section

namespace External.Taylor1981

variable {V : Type*}

/-- `G'` is obtained from `G` by switching the edges `uv`, `xy` into `uy`, `xv`. -/
def IsSwitching (G G' : SimpleGraph V) (u v x y : V) : Prop :=
  G.Adj u v ∧ G.Adj x y ∧ u ≠ y ∧ x ≠ v ∧ ¬ G.Adj u y ∧ ¬ G.Adj x v ∧ s(u, v) ≠ s(x, y) ∧
    G'.edgeSet = (G.edgeSet \ {s(u, v), s(x, y)}) ∪ {s(u, y), s(x, v)}

/-- One switching step. -/
def SwitchStep (G G' : SimpleGraph V) : Prop := ∃ u v x y, IsSwitching G G' u v x y

/-- Two simple graphs on a finite vertex set with the same degrees are joined by a sequence of
switchings (`cite:taylor1981`). -/
theorem switching_connected [Finite V] (G H : SimpleGraph V)
    (hdeg : ∀ i, Nat.card (G.neighborSet i) = Nat.card (H.neighborSet i)) :
    Relation.ReflTransGen SwitchStep G H := by
  sorry

end External.Taylor1981
