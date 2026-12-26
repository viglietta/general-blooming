import StripPositiveFolded

noncomputable section
namespace PairedInteger.Strip.Topology
open FreeNet.Distributed FreeNet.Distributed.Twelve
open FreeNet.Distributed.Twelve.ShellScale.Schedule (build)
open SaddleMount.Strip.Source (explicit_scale wire sourceRadius)
open SaddleMount.Strip.Positive
open SaddleMount.EffectivePlane (Plane residual)
open SaddleMount.Strip (world world_front)
open SaddleMount.ExplicitNormal (dot)
open SaddleShell (Point Placement)
open SaddleShell.DividerMotion (Original Initial Joint)
open SaddleKin (V Frame)
open Socket (oldDock oldFrame oldAngle incline stand_unit supportAngle stand_angle
  centerBits center_fit dock_bound hubSide hubPin HingeAt DockAt)
open ShellScale (tiny tiny_pos tiny_anti tiny_le_one)
open scoped Classical
set_option maxHeartbeats 420000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 100000
variable {m : ℕ} {J : SingleCut.Instance m} {j : ℕ} {ε M : ℝ}
open FreeNet.Distributed.DividerSpine (before)
open Real

structure Mount (J : SingleCut.Instance m) (j : ℕ) (ε M : ℝ) where
  room : Room J j ε M
  root : DockAt J j M
  blade : ∀ b : Blade J, HingeAt J j b M
  joint : Bool → Fin (groups J) → Frame
  bound : ∀ d i, len (joint d i).origin ≤ M
  sector : ∀ d i, Section (joint d i) (supportAngle J j)
    (stand J j (before d i)) (stand J j (some (d,i)))

namespace Folded
variable (D : Folded J j ε)
include D

theorem step_on (f : Room J j ε M) (d : Bool) (i : Fin (groups J)) :
    ∃ F : Frame, len F.origin ≤ M ∧ Section F (supportAngle J j)
      (stand J j (before d i)) (stand J j (some (d,i))) := by
  let p : Tile J := .inl (before d i)
  let q : Tile J := .inl (some (d,i))
  have e : (build J).link p q := ⟨d,i,rfl,rfl⟩
  let k := outer J p q e
  let X := (D.rim p).spatial (D.frame p) k
  have h : residual (stand J j (before d i)) X = 0 := by
    have a : (D.frame p).f = world (stand J j (before d i)) := D.map p
    unfold X Cycle.spatial
    rw [a,world_front (stand_unit J j (before d i)),neg_zero]
  have t : residual (stand J j (some (d,i))) X = 0 := (D.inside p q e).first
  obtain ⟨F,z,g⟩ := Socket.support_seat J j d i h t
  exact ⟨F,z.symm ▸ f.point (D.near p k),g⟩

theorem mount (f : Room J j ε M) : Nonempty (Mount J j ε M) := by
  choose L a b using D.step_on f
  obtain ⟨w⟩ := Socket.hub_frame J j f.digits f.hub
  exact ⟨⟨f,w,fun b => Classical.choice (Socket.hinge_at J j b (f.blade b)),L,a,b⟩⟩

end Folded

namespace Mount
variable (X : Mount J j ε M)

def actual : Tile J → Frame
  | .inl none => X.root.G
  | .inl (some (d,i)) => X.joint d i
  | .inr b => (X.blade b).G

def angle (J : SingleCut.Instance m) (j : ℕ) : Tile J → ℝ :=
  Sum.elim (fun _ => supportAngle J j) (incline J j)

theorem sectors {i l : Tile J} (h : (build J).link i l) :
    Section (X.actual l) (angle J j l) (foldedPlane J j i) (foldedPlane J j l) := by
  rcases i with p|b
  · rcases l with q|b
    · obtain ⟨d,i,rfl,rfl⟩ := h
      exact X.sector d i
    have e : p = (build J).D.mount b := h
    subst p
    exact HingeAt.seated J j b (X.blade b)
  exact False.elim h

include X in
theorem initial (i : Tile J) : Initial (angle J j i) := by
  rcases i with p|b
  · exact (stand_angle J j).1
  exact ⟨(X.blade b).range.1,(X.blade b).range.2.trans_lt (by linarith only [pi_pos])⟩

def setup (D : Folded J j ε) : Setup (build J) (explicit_scale J) ε M where
  raw := X.actual
  chart := D.chart
  rootFirst P := (D.first X.room P).trans (X.root.first P).symm
  base := angle J j
  valid := X.initial
  low _ := (stand_angle J j).2.1
  high b := (X.blade b).range.2
  small _ := (stand_angle J j).2.2.trans X.room.slope
  offsets b := (X.blade b).offset.trans X.room.fine.2.1
  anchors b := (X.blade b).shift.trans X.room.scale
  axes b := (X.blade b).heading.trans X.room.fine.2.2
  supportSize
    | none => (X.room.dock X.root).2
    | some (d,i) => X.bound d i
  bladeSize := X.room.blade
  dockSize := X.room.hub
  dockPoint := (X.room.dock X.root).1
  dockNormal := X.root.direction.trans X.room.fine.1

#print axioms setup
#print axioms Folded.mount
end Mount
end PairedInteger.Strip.Topology
end
