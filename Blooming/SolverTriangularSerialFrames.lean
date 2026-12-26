import SolverPairedDisk
import SolverShellShiftChoices

noncomputable section
namespace FreeNet.Distributed.Twelve.ShellScale.Code.Serial
open Complexity Bridge.GateInit Bridge.Emit
open FiniteDrawing.Compile.Serial (Computes)
open ConvexUnfolding.SectionF.RegisteredListFold (encodeList)
open scoped Classical
set_option maxHeartbeats 600000
set_option synthInstance.maxSize 512

open Paired SaddleKin
variable {Ω : Type} {s : Ω → Word} {A B : Ω → Type}
  [∀ x, Layout (A x)] [∀ x, Layout (B x)]
  {v : ∀ x, A x ⊕ B x} {b : Ω → Bool}

theorem vectorCases (h : Computes s (fun x => code (v x)))
    (f : ∀ x, A x ⊕ B x → V)
    (a : VectorData (Computes.extend s (labels A)) (fun y => f y.1 (.inl y.2)))
    (c : VectorData (Computes.extend s (labels B)) (fun y => f y.1 (.inr y.2))) :
    VectorData s (fun x => f x (v x)) :=
  ⟨Scalar.sumCases (A:=A) (B:=B) (v:=v) h (fun x i => (f x i).x) a.fst c.fst,
   Scalar.sumCases (A:=A) (B:=B) (v:=v) h (fun x i => (f x i).y) a.snd c.snd,
   Scalar.sumCases (A:=A) (B:=B) (v:=v) h (fun x i => (f x i).z) a.thd c.thd⟩

theorem frameCases (h : Computes s (fun x => code (v x)))
    (f : ∀ x, A x ⊕ B x → Frame)
    (a : FrameData (Computes.extend s (labels A)) (fun y => f y.1 (.inl y.2)))
    (c : FrameData (Computes.extend s (labels B)) (fun y => f y.1 (.inr y.2))) :
    FrameData s (fun x => f x (v x)) :=
  ⟨vectorCases (A:=A) (B:=B) (v:=v) h (fun x i => (f x i).origin) a.origin c.origin,
   vectorCases (A:=A) (B:=B) (v:=v) h (fun x i => (f x i).y) a.y c.y,
   vectorCases (A:=A) (B:=B) (v:=v) h (fun x i => (f x i).z) a.z c.z⟩

theorem vectorBranch {p q : Ω → V} (h : Computes s (fun x => [b x]))
    (u : VectorData s p) (w : VectorData s q) :
    VectorData s (fun x => if b x then p x else q x) := by
  constructor
  · apply (Scalar.choose h u.fst w.fst).change
    intro x
    cases b x <;> rfl
  · apply (Scalar.choose h u.snd w.snd).change
    intro x
    cases b x <;> rfl
  · apply (Scalar.choose h u.thd w.thd).change
    intro x
    cases b x <;> rfl

theorem frameBranch {p q : Ω → Frame} (h : Computes s (fun x => [b x]))
    (u : FrameData s p) (w : FrameData s q) :
    FrameData s (fun x => if b x then p x else q x) := by
  constructor
  · convert vectorBranch h u.origin w.origin using 1
    funext x
    cases b x <;> rfl
  · convert vectorBranch h u.y w.y using 1
    funext x
    cases b x <;> rfl
  · convert vectorBranch h u.z w.z using 1
    funext x
    cases b x <;> rfl

#print axioms frameCases
#print axioms frameBranch
end FreeNet.Distributed.Twelve.ShellScale.Code.Serial
