import SolverPairedFrames
import SolverPairedWalk
import SolverShellShiftChainData

noncomputable section
namespace FreeNet.Distributed.Twelve.ShellScale.Code.Paired
open Complexity SaddleShell SaddleShell.DividerMotion Real
open FiniteDrawing.Compile.Serial (Computes)
set_option maxHeartbeats 400000
set_option synthInstance.maxSize 512

variable {Ω : Type} {s : Ω → Word} {a d t : Ω → ℝ}
  {p : Ω → Point} {b : Ω → Bool} {J : Ω → Joint}

structure Angle (s : Ω → Word) (a : Ω → ℝ) : Prop where
  c : Scalar s (fun i => cos (a i))
  u : Scalar s (fun i => sin (a i))

namespace Angle

theorem change {v : Ω → ℝ} (h : Angle s a) (e : ∀ i, a i = v i) :
    Angle s v := (funext e) ▸ h

theorem after (h : Angle s a) : Angle s (fun i => a i - π) :=
  ⟨h.c.neg.change (fun i => by simp [cos_sub]),
    h.u.neg.change (fun i => by simp [sin_sub])⟩

theorem before (h : Angle s a) : Angle s (fun i => π - a i) :=
  ⟨h.c.neg.change (fun i => by simp [cos_sub]),
    h.u.change (fun i => by simp [sin_sub])⟩

theorem inset_read (h : Angle s a) (ht : Scalar s t) :
    Scalar s (fun i => inset (a i) (t i) (t i)) :=
  (ht.add (ht.mul h.c)).div h.u

theorem turn_read (h : Angle s a) (hd : Scalar s d) (ht : Scalar s t) (v : Spatial s p) :
    Spatial s (fun i => turn (d i) (t i) (a i) (p i)) := by
  have x := v.fst.sub hd
  have y := v.snd.sub ht
  exact ⟨(hd.add (x.mul h.c)).sub (y.mul h.u),(ht.add (x.mul h.u)).add (y.mul h.c),v.thd⟩

end Angle

structure JointData (s : Ω → Word) (J : Ω → Joint) : Prop where
  basis : ∃ F, FrameData s F ∧ ∀ x, (J x).frame = (F x).basis
  phase : Angle s (fun i => (J i).start)

namespace JointData

theorem initial (h : JointData s J) (v : Spatial s p) :
    Spatial s (fun x => close (J x) (p x)) := by
  obtain ⟨F,u,e⟩ := h.basis
  have w := u.globalize (h.phase.after.turn_read (Scalar.zero s)
    (Scalar.zero s) (u.localize v))
  have a : (fun x => close (J x) (p x)) = fun x =>
      (F x).basis.symm (turn 0 0 ((J x).start-π) ((F x).basis (p x))) := by
    funext x
    rw [close,FreeNet.Distributed.Twelve.Build.Motion.pose_start,e]
  rw [a]
  exact w

private theorem pick (hb : Computes s (fun x => [b x])) (ht : Scalar s t) :
    Scalar s (fun x => if b x then t x else 0) :=
  (Scalar.choose hb ht (Scalar.zero s)).change fun x => by cases b x <;> simp [List.headD]

theorem terminal (h : JointData s J) (ht : Scalar s t) (hb : Computes s (fun x => [b x]))
    (v : Spatial s p) :
    Spatial s (fun x => lastStep (t x) (b x) (J x) (p x)) := by
  obtain ⟨F,u,e⟩ := h.basis
  have r : Scalar s (fun i => (J i).dx (t i) (b i)) := pick hb (h.phase.inset_read ht)
  have k : Scalar s (fun i => Joint.dy (t i) (b i)) := pick hb ht
  have w := u.globalize (h.phase.before.turn_read r k (u.localize (h.initial v)))
  have a : (fun x => lastStep (t x) (b x) (J x) (p x)) = fun x =>
      (F x).basis.symm (turn ((J x).dx (t x) (b x)) (Joint.dy (t x) (b x))
        (π-(J x).start) ((F x).basis (close (J x) (p x)))) := by
    funext x
    rw [lastStep,Joint.rotate,(J x).finish,e]
  rw [a]
  exact w

#print axioms initial
#print axioms terminal
end JointData
end FreeNet.Distributed.Twelve.ShellScale.Code.Paired
