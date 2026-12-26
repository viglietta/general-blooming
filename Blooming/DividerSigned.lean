import DividerDecision
import DividerPhaseCorner
import DividerMotionIncidenceComplete
import DividerPhaseAttemptMiddle
noncomputable section
namespace FreeNet.Distributed.Twelve
open SaddleShell SaddleShell.DividerMotion SaddleShell.ActualFaces
open scoped Classical
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 512

variable {n : ℕ} {I : SingleCut.Instance n}

namespace Decision
open Bridge Complexity
theorem common (A : Language) (h : TapeSpace.InPSPACE A) :
    ∃ i : Word → NCLWord.Input, PolyTime (fun w => Source.Wire.wiring (i w).2) ∧
      ∀ w, let B := Model.chosen (i w).2
        B.X.ClosedGeometry ∧
        Fintype.card B.X.layout.Face ≤ 700 * (Source.Wire.wiring (i w).2).length + 30030 ∧
        Nonempty (B.data.Attempt first last) ∧
        (A w → B.X.ExactBloom) ∧
        (¬ A w → ∀ M : B.data.Attempt first last, M.collision) ∧
        ∀ rule, (A w ↔ language rule (Source.Wire.wiring (i w).2)) ∧
          (A w ↔ B.data.Blooms rule) := by
  obtain ⟨i,time,ok⟩ := TwoRows.signed_hard A h
  refine ⟨i,Source.Wire.output_poly (i:=i) time,fun w => ?_⟩
  let B := Model.chosen (i w).2
  have f : B.Faithful := Model.chosen_exact _
  exact ⟨B.geometry,B.size_bound,⟨B.trial⟩,fun e => f ((ok w).mp e),
    fun e => B.forced (mt (ok w).mpr e),
    fun rule => ⟨(ok w).trans (table rule _).symm,(ok w).trans (B.iff f rule).symm⟩⟩

private def constantMachine (b : Bool) : Machine :=
  ⟨0,0,fun _ _ => .halt b⟩

private theorem constantSpace (b : Bool) : TapeSpace.InPSPACE (fun _ => b = true) := by
  apply TapeSpace.of_inP
  refine ⟨constantMachine b,⟨1,0,fun w => ⟨1,b,Tape.ofInput w,le_rfl,rfl⟩⟩,?_⟩
  intro w
  constructor
  · intro h
    subst b
    exact ⟨1,Tape.ofInput w,rfl⟩
  · rintro ⟨t,u,h⟩
    cases t with
    | zero => contradiction
    | succ t =>
      change some (b,Tape.ofInput w) = some (true,u) at h
      exact (Prod.mk.inj (Option.some.inj h)).1

private theorem answer (b : Bool) : ∃ i : NCLWord.Input, b = true ↔ i.2.canReverse := by
  obtain ⟨i,_,ok⟩ := TwoRows.signed_hard _ (constantSpace b)
  exact ⟨i [],ok []⟩

theorem both : ∀ b : Bool, ∃ i : NCLWord.Input, let B := Model.chosen i.2
    B.X.ClosedGeometry ∧ Nonempty (B.data.Attempt first last) ∧
    (b = true → B.X.ExactBloom) ∧
    (b = false → ∀ M : B.data.Attempt first last, M.collision) ∧
    (∀ rule, B.data.Blooms rule ↔ b = true) := by
  intro b
  obtain ⟨i,h⟩ := answer b
  let B := Model.chosen i.2
  have f : B.Faithful := Model.chosen_exact _
  exact ⟨i,B.geometry,⟨B.trial⟩,fun p => f (h.mp p),
    fun q => B.forced (fun r => Bool.false_ne_true (q.symm.trans (h.mpr r))),
    fun rule => (B.iff f rule).trans h.symm⟩

#print axioms both
#print axioms common
end Decision
end FreeNet.Distributed.Twelve
