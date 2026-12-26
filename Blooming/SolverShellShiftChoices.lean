import SolverShellShiftFlags
import SolverShellShiftVector
import SolverTriangularSerialSum

noncomputable section
namespace FreeNet.Distributed.Twelve.ShellScale.Code
open Complexity SaddlePolygon
open FiniteDrawing.Compile.Serial (Computes)
open scoped Classical
set_option maxHeartbeats 300000

variable {Ω : Type} {s : Ω → Word} {A B : Ω → Type}
  [∀ x, Serial.Layout (A x)] [∀ x, Serial.Layout (B x)]
  {v : ∀ x, A x ⊕ B x} {p q : Ω → Point} {b : Ω → Bool} {P : Ω → Prop}

theorem Flag.bit (h : Computes s (fun x => [b x])) : Flag s (fun x => b x = true) :=
  ofTest (h.change fun _ => by simp)

theorem Flag.off (h : Computes s (fun x => [b x])) : Flag s (fun x => b x = false) :=
  (bit h).neg.iff fun _ => by simp

theorem Flag.sumCases (h : Computes s (fun x => Serial.code (v x)))
    (f : ∀ x, A x ⊕ B x → Prop)
    (u : Flag (Computes.extend s (Serial.labels A)) (fun y => f y.1 (.inl y.2)))
    (w : Flag (Computes.extend s (Serial.labels B)) (fun y => f y.1 (.inr y.2))) :
    Flag s (fun x => f x (v x)) :=
  ofTest (Serial.readSum (A:=A) (B:=B) (v:=v) h (fun x a => [decide (f x a)]) u.run w.run)

theorem Scalar.sumCases (h : Computes s (fun x => Serial.code (v x)))
    (f : ∀ x, A x ⊕ B x → ℝ)
    (u : Scalar (Computes.extend s (Serial.labels A)) (fun y => f y.1 (.inl y.2)))
    (w : Scalar (Computes.extend s (Serial.labels B)) (fun y => f y.1 (.inr y.2))) :
    Scalar s (fun x => f x (v x)) := by
  obtain ⟨l,t,e⟩ := u
  obtain ⟨r,g,d⟩ := w
  let z := fun x => Sum.elim (fun a => l ⟨x,a⟩) (fun b => r ⟨x,b⟩)
  refine ⟨fun x => z x (v x),Serial.readSum (A:=A) (B:=B) (v:=v) h
    (fun x a => (z x a).code) t g,fun x => ?_⟩
  change (z x (v x)).eval = f x (v x)
  cases v x with
  | inl a => exact e ⟨x,a⟩
  | inr b => exact d ⟨x,b⟩

theorem PointData.sumCases (h : Computes s (fun x => Serial.code (v x)))
    (f : ∀ x, A x ⊕ B x → Point)
    (u : PointData (Computes.extend s (Serial.labels A)) (fun y => f y.1 (.inl y.2)))
    (w : PointData (Computes.extend s (Serial.labels B)) (fun y => f y.1 (.inr y.2))) :
    PointData s (fun x => f x (v x)) :=
  ⟨Scalar.sumCases (A:=A) (B:=B) (v:=v) h (fun x a => (f x a).1) u.fst w.fst,
   Scalar.sumCases (A:=A) (B:=B) (v:=v) h (fun x a => (f x a).2) u.snd w.snd⟩

theorem PointData.branch [DecidablePred P] (h : Flag s P) (a : PointData s p) (b : PointData s q) :
    PointData s (fun x => if P x then p x else q x) :=
  ⟨(Scalar.branch h.run a.fst b.fst).change fun _ => by split <;> rfl,
   (Scalar.branch h.run a.snd b.snd).change fun _ => by split <;> rfl⟩

#print axioms PointData.sumCases
end FreeNet.Distributed.Twelve.ShellScale.Code
