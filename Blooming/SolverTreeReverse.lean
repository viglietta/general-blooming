import SolverTreePatch
import SolverTreePivot
import SolverSampleLayoutCode

namespace TriangleTree.Growth
open Relation Set
open scoped Classical
noncomputable section
set_option maxHeartbeats 180000

open Book.Clear.Order.Layout
namespace Page
variable {n : ℕ} (h : 0 < n)

def middle (n : ℕ) : Tile .right n := extra .right n false
def endcap (n : ℕ) : Tile .right n := extra .right n true

theorem mid_edge : (ordered .right h).step (middle n) (ordered .right h).root := by
  constructor
  · intro e
    have t := congrArg (fun x => (indices x).b) e
    change 2*n+1 = 2*n at t
    omega
  change parent h (middle n) = spine .right n
  simp [parent,middle,extra,spine,upper]

theorem end_edge : (ordered .right h).step (endcap n) (middle n) := by
  constructor
  · intro e
    have t := congrArg (fun x => (indices x).b) e
    change 2*n+2 = 2*n at t
    omega
  change parent h (endcap n) = middle n
  simp [endcap,extra,upper,parent,middle]

#print axioms end_edge
end Page
end
end TriangleTree.Growth
