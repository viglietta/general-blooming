import SolverTreePivot

namespace TriangleTree.Growth
open Relation Set
open scoped Classical
noncomputable section
set_option maxHeartbeats 180000

namespace Rooted
variable {ι : Type} (T : Rooted ι)

structure View (c : ι) where
  tree : Rooted ι
  focus : tree.root = c
  same : ∀ i j, tree.adj i j ↔ T.adj i j

def start : T.View T.root := ⟨T,rfl,fun _ _ => Iff.rfl⟩

variable {T} {i j : ι}
namespace View
variable (V : T.View i) (a : T.adj j i)

include a in
theorem towards : V.tree.step j V.tree.root := by
  have b := (V.same j V.tree.root).mpr (by rw [V.focus]; exact a)
  exact b.resolve_right (fun e => e.1 rfl)

def move : T.View j where
  tree := V.tree.pivot j (V.towards a)
  focus := rfl
  same x y := (V.tree.pivot_edges j (V.towards a) x y).trans (V.same x y)

theorem bound (x : ι) : (V.move a).tree.rank x ≤ V.tree.rank x + 1 := by
  simp only [move,pivot]; split <;> omega

end View

def face (T : Rooted ι) (i : ι) : T.View i :=
  if e : i = T.root then e.symm ▸ T.start
  else (face T (T.parent i)).move (T.step_up i e)
termination_by T.rank i
decreasing_by exact T.drops i (by assumption)

#print axioms View.move
#print axioms face
end Rooted
end
end TriangleTree.Growth
