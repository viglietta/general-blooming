import SolverRelayChild
import SolverRelaySound

namespace Bridge.Workspace.Relay.Machine
open Complexity ConvexUnfolding GateInit Param Param.Address
open Emit (ones)
noncomputable section

variable {X : Type} {D : Data X} {s : X → Word} {N : X → ℕ}
variable {M : Machine D s N} {d : Sweeps D}

theorem fast (r : M.Ready d) : (M.family d).Fast (M.step d) := by
  have hw := r.toInput.width
  have zero : Space M.liveCode (fun _ => [false]) := Space.poly (const_poly [false])
  have left : Space M.liveCode (fun a => (d a).source.val) := (Short.const _ 0).field hw
  have right : Space M.liveCode (fun a => (d a).target.val) := (Short.const _ 1).field hw
  refine ⟨M.live,M.bit d,hw.unarySucc,zero.cat left,zero.cat right,?_⟩
  intro Y u a i j ctx hi hj
  exact call (a:=a) (i:=i) (j:=j) r ctx hi hj

theorem run (r : M.Ready d) (init : X → Task D)
    (start : Space s (fun x => M.code (init x))) (base : ∀ x, (init x).x = x) :
    Space s (fun x => [accepts d (init x)]) := by
  apply Descent.Family.solve (fast r) init start base M.room_space M.bound M.dim
  intro x
  change (init x).rank ≤ D.n x
  rw [Task.rank,base x]
  split
  · exact Nat.zero_le _
  · exact Nat.sub_le _ _

#print axioms run
end
end Bridge.Workspace.Relay.Machine
