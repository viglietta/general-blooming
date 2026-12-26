import DividerPoseSafeGap
import DividerSpineTile
import WholeFrame

noncomputable section
namespace FreeNet.Distributed.Twelve
open SaddleKin SaddleMount.DividerPose
open scoped Classical
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 512
variable {r D₀ : ℝ} {n : ℕ} {I : SingleCut.Instance n}
variable (Z : Scheme I) (S : Twelve.Scale I r D₀)
open Real DividerLine

namespace Scheme

def lineFrame (d : Side) (r a t : ℝ) : Frame where
  origin := d.hinge (1/r^3) (r^10) t a 0
  y := normalized (qDir (r^10))
  z := normalized (d.axis (r^10) a)
  sy := norm_unit (q_pos _)
  sz := norm_unit (by cases d; exact sq_leftD _ _; exact sq_rightD _ _)
  orth := normal_perp (by cases d <;> simp only [Side.axis,leftD,rightD,dot,qDir] <;> ring)

def swing (s : Bool) (i : Fin (groups I)) : Frame :=
  if s then lineFrame .right r (slopeAt S.rightChain (Angles.col Z i))
    (aimAt S.rightChain (Angles.col Z i))
  else lineFrame .left r (slopeAt S.leftChain (Angles.row Z i))
    (aimAt S.leftChain (Angles.row Z i))

def frame : Tile I → Frame
  | .inl none => S.dock
  | .inl (some (s,i)) => Z.swing S s i
  | .inr (.inl l) => (Front.soundL Z S l).sectionFrame
  | .inr (.inr k) => (Front.soundR Z S k).sectionFrame

def angle (σ : ℝ) (q : Blade I → ℝ) : Tile I → ℝ
  | .inl _ => π-σ
  | .inr (.inl l) => Front.inclination .left ((Z.board S).row l) (q (.inl l))
  | .inr (.inr k) => Front.inclination .right ((Z.board S).col k) (q (.inr k))

def action (σ : ℝ) (q : Blade I → ℝ) (i : Tile I) (P : SaddleShell.Point) :=
  (Z.frame S i).basis.symm
    (SaddleShell.turn 0 0 (Z.angle S σ q i-π) ((Z.frame S i).basis P))

def direction (j : ℕ) : ℝ := if j%2 = 0 then 1 else -1

end Scheme
end FreeNet.Distributed.Twelve
