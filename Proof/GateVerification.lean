import GateDecision
import GateSurface
import IntegerTriangleHard
noncomputable section
namespace ContinuousBlooming.Drawings.Integer.Gate
open SaddleShell FiniteDrawing
open scoped Classical
set_option maxHeartbeats 500000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 100000
open Complexity
open Bridge.Emit (ones)
open FreeNet.Distributed.Twelve.ShellScale.Code (Flag Count)
open FiniteDrawing.Compile.Serial (Computes)
open Triangles (solid)
variable {X Y : Type} {s : X → Word} {t : Y → Word} {n : X → ℕ}


open Bridge.TapeSpace (InPSPACE)
open Triangles (read_code)

theorem checks : LocalTest := surface_cost (f:=id) (Computes.source code)

theorem recognition (m : Model) : InP (accepted m) :=
  (validated checks m).1

theorem upper (m : Model) (r : ContactPolicy) (b : Bool) : InPSPACE (problem m r b) :=
  (validated checks m).2 r b

theorem rejects_malformed (m : Model) (r : ContactPolicy) (b : Bool) (w : Word)
    (h : ¬ ∃ f, code f = w) : ¬problem m r b w := by
  rintro ⟨f,c,_⟩
  exact h ⟨f,c⟩

theorem rejects_invalid {m : Model} (r : ContactPolicy) (b : Bool) {f : File}
    (h : ¬Legal m f) : ¬problem m r b (code f) := by
  exact fun a => h ((on_file m f).mp ((check_motion _ _ _ _).mp a).1)

theorem decision (m : Model) (r : ContactPolicy) (b : Bool) (f : File) :
    problem m r b (code f) ↔ Legal m f ∧ ∃ M : Motion (solid f) r, b = true → M.Strict := by
  rw [check_motion,on_file,read_code]

theorem validate_and_decide (m : Model) :
    ∃ p : Word → Word, PolyTime p ∧
      (∀ w, (p w).headD false = true ↔ ∃ f, code f = w ∧ Legal m f) ∧
      ∀ r b w, problem m r b w ↔
        (p w).headD false = true ∧ language r b w := by
  obtain ⟨p,c,a⟩ := verifier checks m
  exact ⟨p,c,fun w => (a w).symm,fun r b w =>
    (check_motion m r b w).trans (and_congr_left' (a w))⟩

#print axioms recognition
#print axioms validate_and_decide
#print axioms upper
end ContinuousBlooming.Drawings.Integer.Gate
end
