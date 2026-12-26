import SolverRelayDecision

namespace Bridge.Workspace.Relay.Machine
open ConvexUnfolding GateInit Complexity Param Param.Address
open Emit (ones)
open scoped Classical
noncomputable section

variable {X : Type} {D : Data X} {s : X → Word} {N : X → ℕ}
variable {M : Machine D s N} {d : Sweeps D} {Y : Type} {u : Y → Word} {a : Y → Live D}
    {i j : ∀ y, Port d (a y)}

theorem close (ctx : Space u (fun y => M.liveCode (a y))) (b : Bool) :
    Space u (fun y => M.code ((a y).val.finish b)) := by
  obtain ⟨h,k,_,_,l,r⟩ := M.unpack
  let v y := (a y).val
  exact (h.lift v ctx).pair ((k.lift v ctx).pair ((Space.poly (const_poly [true])).pair
    ((Space.poly (const_poly [b])).pair ((l.lift v ctx).pair (r.lift v ctx)))))

theorem next (r : M.Ready d) (ctx : Space u (fun y => M.liveCode (a y)))
    (hi : Space u (fun y => (i y).val)) (hj : Space u (fun y => (j y).val))
    (h : ∀ y, save d (a y) (i y) (j y)) :
    Space u (fun y => M.code (advance d (a y) (i y) (j y) (h y))) := by
  let x y := (a y).val.x
  obtain ⟨top,k⟩ := context ctx
  have hn := M.dim.lift x top
  have l := M.codes.write x top hn (fun y => (h y).1) (points (i:=i) r ctx hi)
  have t := M.codes.write x top hn (fun y => (h y).2) (points (i:=j) r ctx hj)
  have off : Space u (fun _ => [false]) := Space.poly (const_poly [false])
  exact top.pair (k.unarySucc.pair (off.pair (off.pair (l.pair t))))

theorem call (r : M.Ready d) (ctx : Space u (fun y => M.liveCode (a y)))
    (hi : Space u (fun y => (i y).val)) (hj : Space u (fun y => (j y).val)) :
    Space u (fun y => M.code (child d (a y) (i y) (j y))) := by
  obtain ⟨hit,check⟩ := tests (i:=i) (j:=j) r ctx hi hj
  let p y := both d (a y) (i y) (j y) ∧ save d (a y) (i y) (j y)
  have go := next (a:=fun z : Subtype p => a z.val)
    (i:=fun z => i z.val) (j:=fun z => j z.val) r
    (ctx.pull Subtype.val) (hi.pull Subtype.val) (hj.pull Subtype.val) (fun z => z.property.2)
  have path := Space.whenTrue (p:=p) check go
  apply (hit.cond (close ctx true) (check.cond path (close ctx false))).change
  intro y
  by_cases e : direct d (a y) (i y) (j y)
  · simp [child,e]
  by_cases h : p y
  · unfold p at h
    simp [child,e,p,h]
  · unfold p at h
    simp [child,e,h]

#print axioms call
end
end Bridge.Workspace.Relay.Machine
