import SolverRelayLift
import SolverRelayMachine

namespace Bridge.Workspace.Relay.Profile
open Complexity FiniteDrawing.FiniteZero Thom Sweep Set LeanCanny.ETR
open Triangular Param Param.Address
open Emit (ones)
noncomputable section

variable {X : Type} {D : Data X} {s : X → Word} {B : X → ℕ}

structure Effective (s : X → Word) (F : Profile D) : Prop where
  P : Space s (fun x => (D.P x).toData.toBits)
  M : Short (Polar.request s D.n) F.M
  N : Short (Polar.request s D.n) F.N
  c : AxisAccess (Polar.request s D.n) (n:=fun i => D.n i.1) F.c

variable {F : Profile D}

theorem prepare (M : Machine D s B) (fast : Effective s F) :
    ∃ d : Sweeps D, M.Ready d ∧ ∀ a, F.Encloses a d := by
  let x := fun a : Relay.Live D => a.val.x
  let r := fun a : Relay.Live D => a.val.query
  have ctx : Space M.liveCode (fun a => s (x a)) := M.unpack.1.pull Subtype.val
  have k : Space M.liveCode (fun a => ones a.val.k) := M.unpack.2.1.pull Subtype.val
  have req : Space M.liveCode (fun a => Polar.request s D.n (site a)) := ctx.pair k
  have hn := M.dim.lift x ctx
  have hp := fast.P.lift x ctx
  have hh : Space M.liveCode (fun a => (r a).h.toData.toBits) := k.variableTerm
  have l : VectorRead M.liveCode (n:=fun a => (r a).n) (fun a => (r a).src) := by
    intro Y u a i e hi
    exact M.read.1 (fun y => (a y).val) i e hi
  have w : VectorRead M.liveCode (n:=fun a => (r a).n) (fun a => (r a).dst) := by
    intro Y u a i e hi
    exact M.read.2 (fun y => (a y).val) i e hi
  have axes : AxisAccess M.liveCode (n:=fun a => (r a).n) (fun a => F.c (site a)) := by
    intro Y u a i e hi
    exact fast.c (site ∘ a) i (req.lift a e) hi
  have z (a : Relay.Live D) : (D.p (x a)).eval (altitude (r a) (r a).src) = 0 := by
    rw [show altitude (r a) = _ from height_eq a]
    exact a.val.left (index a)
  have y (a : Relay.Live D) : (D.p (x a)).eval (altitude (r a) (r a).dst) = 0 := by
    rw [show altitude (r a) = _ from height_eq a]
    exact a.val.right (index a)
  obtain ⟨d,ready,fine⟩ := Envelope.prepare (r:=r) (c:=fun a => F.c (site a))
    hn hp hh l w (M.codes.roots.lift x ctx) z y k (fast.M.lift site req) (fast.N.lift site req) axes
  exact ⟨d,⟨⟨ready.toInput.toReadable,hn,FiberTest.ofTerms hn hp hh⟩,l,w⟩,fine⟩

#print axioms prepare
end
end Bridge.Workspace.Relay.Profile
