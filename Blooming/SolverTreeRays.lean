import SolverTreeCoverage

namespace TriangleTree.Growth
open Relation Set
open scoped Classical
noncomputable section
set_option maxHeartbeats 180000

open Book.Jacket Book.Jacket.Casing
open Blade.Joint (Corner)
open Book.Clear.Order.Layout
open SaddleKin (Side)
open Fill (hubs index index_value rays)
namespace Node
variable {d : Side} {n : ℕ} {α : Type}

theorem ray_start (i : Fin (n+1)) : ray i .lo = Border.turn (n:=n) i := Fin.ext (ray_one i)

theorem first_edge (i : Fin (n+1)) (b : Bool) :
    endpoint (Border.turn (n:=n) i) b ∈ range (ray i) := by
  cases b
  · exact ⟨.lo,ray_start i⟩
  refine ⟨.hi,?_⟩
  change index (n+2) (i.val+2) = Border.turn (n:=n) i + 1
  have e : index (n+2) (i.val+1) = Border.turn (n:=n) i := ray_start i
  exact (Fill.index_step (show i.val+1 < n+2 by omega)).trans (congrArg (· + 1) e)

theorem last_edge (b : Bool) :
    endpoint (Fin.last (n+2)) b ∈ range (ray (Fin.last n)) := by
  cases b
  · exact ⟨.hi,Fin.ext (ray_two (Fin.last n))⟩
  exact ⟨.apex,(ray_zero (Fin.last n)).trans (by simp [endpoint])⟩

#print axioms first_edge
#print axioms last_edge
end Node
end
end TriangleTree.Growth
