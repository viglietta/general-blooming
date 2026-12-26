import DividerOrigin
import DividerPoseSafeStage
import FlatNecessary
noncomputable section
namespace FreeNet.Distributed.Twelve
open SaddleMount SaddleMount.GuardChord SaddlePolygon
open scoped Classical
set_option maxHeartbeats 400000
set_option synthInstance.maxSize 512

variable {n : ℕ} {I : SingleCut.Instance n} {r : ℝ}

open SaddleMount.DividerPose
abbrev Spins (I : SingleCut.Instance n) := FreeNet.Angles (X (Bits I) (Rows I)) (Y (Bits I) (Rows I))
namespace Front
variable {D : ℝ} (Z : Scheme I) (S : Scale I r D)
theorem room_high {N : ℕ} (T : Space r N) : (N:ℝ)+1 ≤ 1/r := by
  have hr := T.pos
  have a : 1/(1000*r) = (1/r)/1000 := by field_simp
  have u : 2 ≤ 1/r := (le_div_iff₀ hr).mpr (by linarith [T.tiny])
  linarith only [a,u,T.room]

def rig : FreeNet.Layout (X (Bits I) (Rows I)) (Y (Bits I) (Rows I)) where
  r := r
  imax := Fintype.card (Row I)
  jmax := Fintype.card (Col I)
  row l := ((Z.board S).row l).i
  col k := ((Z.board S).col k).i
  A l := ((Z.board S).row l).A
  B k := ((Z.board S).col k).A
  small := S.left.toSmall
  im := room_high S.left
  jm := room_high S.right
  rows l := ⟨(Z.board S).positive l,Nat.cast_le.mpr (place_le _ _)⟩
  cols k := ⟨(Z.board S).positive' k,Nat.cast_le.mpr (place_le _ _)⟩
  left l k ne := by
    rcases (Z.board S).separate k l ne with h|h
    · exact (le_sub_iff_add_le.mpr (by rwa [add_comm])).trans (le_abs_self _)
    · rw [abs_sub_comm]
      exact (le_sub_iff_add_le.mpr (by rwa [add_comm])).trans (le_abs_self _)
  right l k ne := by
    rcases (Z.board S).separate' k l ne with h|h
    · exact (le_sub_iff_add_le.mpr (by rwa [add_comm])).trans (le_abs_self _)
    · rw [abs_sub_comm]
      exact (le_sub_iff_add_le.mpr (by rwa [add_comm])).trans (le_abs_self _)
  ha l := ⟨(soundL Z S l).direction,(abs_le.mp ((Z.board S).row l).slope).2⟩
  hb k := ⟨(soundR Z S k).direction,(abs_le.mp ((Z.board S).col k).slope).2⟩

def orbit (a : Angles I) (b : Spins I) : Blade I → Point → SaddleShell.Point :=
  Sum.elim
    (fun l v => Pose.xyz (path (a.L Z S) (DividerTree.phase (Z.D.mount (.inl l)))
      ((rig Z S).rotL b l v.1 v.2)))
    (fun k v => Pose.xyz (path (a.R Z S) (DividerTree.phase (Z.D.mount (.inr k)))
      ((rig Z S).rotR b k v.1 v.2)))

def picture (a : Angles I) (b : Spins I) : Divider.Picture (Blade I) :=
  ⟨(Z.board S).generators, orbit Z S a b⟩

theorem agree (a : Angles I) (p : Signals I) :
    picture Z S a ((rig Z S).angles p) = (a.pose Z S p).picture (Z.board S) := by
  unfold picture Pose.picture
  refine congrArg (Divider.Picture.mk (Z.board S).generators) ?_
  funext i x
  rcases i with l|k
  · simp only [orbit,Pose.put,Sum.elim_inl,Layout.rotL,Layout.angles,Spin.dial,signal,Angles.pose]
    rw [show (rig Z S).q * readL p l = r^27*readL p l/2 by
      change r^27/2*_ = _
      ring]
    rfl
  · simp only [orbit,Pose.put,Sum.elim_inr,Layout.rotR,Layout.angles,Spin.dial,signal,Angles.pose]
    rw [show (rig Z S).q * readR p k = r^27*readR p k/2 by
      change r^27/2*_ = _
      ring]
    rfl

theorem hub (a : Angles I) (b : Spins I) (v : Point) :
    orbit Z S a b (.inl Z.D.leftHub) v =
    Pose.xyz ((rig Z S).rotL b Z.D.leftHub v.1 v.2) := by
  simp only [orbit,Sum.elim_inl,Z.D.left_hub,DividerTree.phase,path]

#print axioms agree
end Front
end FreeNet.Distributed.Twelve
