import SolverRelayBase
import SolverContactRadiusAnchors

namespace Bridge.Workspace.Relay.Machine
open Complexity Param Param.Address FiniteDrawing.FiniteZero Thom
open Emit (ones)
open scoped Classical
noncomputable section

variable {X : Type} {D : Data X} {s : X → Word} {N : X → ℕ}
variable (M : Machine D s N) (d : Sweeps D)

abbrev Ready := Layered.Ready M.liveCode (fun a => a.val.query) d

variable {M d} {Y : Type} {u : Y → Word} {a : Y → Live D}
    {i j : ∀ y, Port d (a y)}

theorem context (ctx : Space u (fun y => M.liveCode (a y))) :
    Space u (fun y => s (a y).val.x) ∧ Space u (fun y => ones (a y).val.k) :=
  ⟨M.unpack.1.lift (fun y => (a y).val) ctx,M.unpack.2.1.lift (fun y => (a y).val) ctx⟩

theorem points (r : M.Ready d) (ctx : Space u (fun y => M.liveCode (a y)))
    (hi : Space u (fun y => (i y).val)) :
    VectorRead (n:=fun y => D.n (a y).val.x) u (fun y => point d (a y) (i y)) :=
  Layered.anchor_read (i:=i) (r.lift a ctx) hi

theorem tests (r : M.Ready d) (ctx : Space u (fun y => M.liveCode (a y)))
    (hi : Space u (fun y => (i y).val)) (hj : Space u (fun y => (j y).val)) :
    Space u (fun y => [decide (direct d (a y) (i y) (j y))]) ∧
    Space u (fun y => [decide (both d (a y) (i y) (j y) ∧ save d (a y) (i y) (j y))]) := by
  let x y := (a y).val.x
  have h := (context ctx).1
  have ok := (Layered.allowed_space (i:=i) (r.lift a ctx) hi).andDecide
    (Layered.allowed_space (i:=j) (r.lift a ctx) hj)
  have l : VectorRead (n:=fun y => D.n (x y)) u (fun y => point d (a y) (i y)) := points (i:=i) r ctx hi
  have t : VectorRead (n:=fun y => D.n (x y)) u (fun y => point d (a y) (j y)) := points (i:=j) r ctx hj
  have equal := VectorRead.same (a:=fun y => point d (a y) (i y))
    (b:=fun y => point d (a y) (j y)) (Short.ofUnary (M.dim.lift x h)) l t
  have same := Layered.same_body (i:=i) (j:=j) hi hj
  have pick := (M.listed (x:=x) (z:=fun y => point d (a y) (i y)) h l).andDecide (M.listed (x:=x) (z:=fun y => point d (a y) (j y)) h t)
  constructor
  · apply (same.orDecide (ok.andDecide equal)).change
    intro y
    simp only [List.cons.injEq,and_true]
    rw [Bool.eq_iff_iff,decide_eq_true_eq,decide_eq_true_eq]
    exact Iff.rfl
  · apply (ok.andDecide pick).change
    intro y
    simp only [List.cons.injEq,and_true]
    rw [Bool.eq_iff_iff,decide_eq_true_eq,decide_eq_true_eq]
    exact Iff.rfl

#print axioms tests
end
end Bridge.Workspace.Relay.Machine
