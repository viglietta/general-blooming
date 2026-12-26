import SolverPairedJoints
import SolverShellShiftSource

noncomputable section
namespace FreeNet.Distributed.Twelve.ShellScale.Code.Paired
open Complexity
open FiniteDrawing.Compile.Serial (Computes)
set_option maxHeartbeats 450000
set_option synthInstance.maxSize 512

variable {Ω : Type} {s : Ω → Word} {n : Ω → ℕ}
  {I : ∀ x, SingleCut.Instance (n x)} (B : ∀ x, Model (I x))

structure Parameters (s : Ω → Word) (B : ∀ x, Model (I x)) : Prop where
  radius : Scalar s (fun x => (B x).r)
  reach : Scalar s (fun x => (B x).D)
  phase : Angle s (fun x => (B x).σ)
  scale : Scalar s (fun x => (B x).μ)

theorem parameters_read (w : Ω → Word)
    (h : Computes s w) (m : ∀ x, Matches (w x) (B x)) :
    Parameters s B := by
  have u := Scalar.written (v:=frontLiteral) front_cost id
  have v := Scalar.written (v:=leverLiteral) lever_cost id
  have c := Scalar.written (v:=fun y => cosine (chosenKey y)) (cosine_cost chosen_cost) id
  have z := Scalar.written (v:=fun y => sine (chosenKey y)) (sine_cost chosen_cost) id
  have t := Scalar.written (v:=fun y => thickness (chosenKey y) (cap y.length+1))
    (thickness_cost chosen_cost Unary.bound_plus_one) id
  exact ⟨(u.lift w h).change (fun x => (m x).1.symm),
    (v.lift w h).change (fun x => (m x).2.1.symm),
    ⟨(c.lift w h).change (fun x => (m x).2.2.1.symm),
      (z.lift w h).change (fun x => (m x).2.2.2.1.symm)⟩,
    (t.lift w h).change (fun x => (m x).2.2.2.2.symm)⟩

theorem Parameters.depth_read {B : ∀ x, Model (I x)} (h : Parameters s B) :
    Scalar s (fun x => SaddleShell.DividerMotion.depth (B x).μ) :=
  (h.scale.pow 10).pow 2

theorem Parameters.dock {B : ∀ x, Model (I x)} (h : Parameters s B) :
    FrameData s (fun x => (B x).S.dock) :=
  dock_data ((Scalar.one s).div (h.radius.pow 40))
    ((Scalar.one s).div (h.radius.pow 3)) (h.radius.pow 10)

#print axioms parameters_read
#print axioms Parameters.dock
end FreeNet.Distributed.Twelve.ShellScale.Code.Paired
