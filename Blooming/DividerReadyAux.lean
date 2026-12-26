import DividerDrive
import DividerPoseBarrier

noncomputable section
namespace FreeNet.Distributed.Twelve
open SaddleMount SaddleMount.GuardChord SaddlePolygon
open scoped Classical
set_option maxHeartbeats 600000
set_option synthInstance.maxSize 512

variable {n : ℕ} {I : SingleCut.Instance n} {r : ℝ}

open SaddleMount.DividerPose
abbrev Signals (I : SingleCut.Instance n) := FreeNet.Distributed.Room (Bits I) (Rows I)
namespace Angles
variable {D : ℝ} (a : Angles I) (Z : Scheme I) (S : Scale I r D) (hD : RoomFor I D)
  (p : Signals I)

theorem phase_bound {q} (s : DividerTree.Support q) : DividerTree.phase s ≤ 2*q := by
  rcases s with _|⟨_|_,i⟩ <;> simp [DividerTree.phase]
  omega

theorem cap {m : ℕ} (hm : m ≤ 2*groups I) (S : Scale I r D) :
    levels r D m ≤ r^44/10 := by
  linarith only [S.small m hm,mul_le_mul_of_nonneg_right S.large (S.tiny hm).1.le,
    (S.tiny hm).1]

theorem still {i j w : ℝ} (h : 12 ≤ D) (hr : 0 < r) (hw : 0 < w) :
    DividerPose.Valid r i j D w idle := by
  have z : 0 ≤ 2/r^3 := by positivity
  refine ⟨⟨?_,?_,?_⟩,?_,?_,?_,?_,?_,?_,?_⟩ <;> norm_num [idle,Pivot.first,SaddleKin.cross,SaddleKin.sub]
  all_goals linarith

include hD

theorem validL (closed : (a.pose Z S p).Closed r D) (l : Row I) (k : Col I)
    (m : ℕ) (hm : m ≤ 2*groups I) :
    DividerPose.Valid r ((Z.board S).row l).i ((Z.board S).col k).i D (levels r D m)
      (a.L Z S m) := by
  by_cases g : m < 2*groups I ∧ m%2 = 0
  · let z : Fin (groups I) := ⟨m/2,by omega⟩
    have e : m = 2*z.val := by dsimp [z]; omega
    have h := closed.1 z
    change |(a.L Z S (2*z.val)).sn| ≤ _ ∧ 0 ≤ (a.L Z S (2*z.val)).cs at h
    rw [a.left] at h
    rw [e,a.left]
    have bound : |((Z.board S).row l).i| ≤ D/3 := by
      change |(Z.rowNum l:ℝ)| ≤ _
      rw [abs_of_nonneg (Nat.cast_nonneg _)]
      exact (Nat.cast_le.mpr (place_le _ _)).trans hD.left
    exact (rowPhysical Z S hD z).left ((Z.board S).row l).row ((Z.board S).col k).row
      bound (a.circle (2*z.val)) h.2 h.1
  rw [L,dite_eq_right g]
  exact still hD.large S.left.pos (S.tiny hm).1

theorem validR (closed : (a.pose Z S p).Closed r D) (l : Row I) (k : Col I)
    (m : ℕ) (hm : m ≤ 2*groups I) :
    DividerPose.Valid r ((Z.board S).row l).i ((Z.board S).col k).i D (levels r D m)
      (a.R Z S m) := by
  by_cases g : m < 2*groups I ∧ m%2 = 1
  · let z : Fin (groups I) := ⟨m/2,by omega⟩
    have e : m = 2*z.val+1 := by dsimp [z]; omega
    have h := closed.2 z
    change |(a.R Z S (2*z.val+1)).sn| ≤ _ ∧ 0 ≤ (a.R Z S (2*z.val+1)).cs at h
    rw [a.right] at h
    rw [e,a.right]
    have bound : |((Z.board S).col k).i| ≤ D/3 := by
      change |(Z.colNum k:ℝ)| ≤ _
      rw [abs_of_nonneg (Nat.cast_nonneg _)]
      exact (Nat.cast_le.mpr (place_le _ _)).trans hD.right
    exact (colPhysical Z S hD z).right ((Z.board S).row l).row ((Z.board S).col k).row
      bound (a.circle (2*z.val+1)) h.2 h.1
  rw [R,dite_eq_right g]
  exact still hD.large S.left.pos (S.tiny hm).1

theorem leftChain (closed : (a.pose Z S p).Closed r D) (l : Row I) (k : Col I) (m : ℕ) (hm : m ≤ 2*groups I) :
    Chain r ((Z.board S).row l).i ((Z.board S).col k).i D (levels r D) (a.L Z S) m :=
  ⟨fun j hj => a.validL Z S hD p closed l k j (le_trans hj.le hm),
   SupportGuard.geometric S.large (pow_pos S.left.pos 45),(S.tiny hm).2⟩

theorem rightChain (closed : (a.pose Z S p).Closed r D) (l : Row I) (k : Col I) (m : ℕ) (hm : m ≤ 2*groups I) :
    Chain r ((Z.board S).row l).i ((Z.board S).col k).i D (levels r D) (a.R Z S) m :=
  ⟨fun j hj => a.validR Z S hD p closed l k j (le_trans hj.le hm),
   SupportGuard.geometric S.large (pow_pos S.left.pos 45),(S.tiny hm).2⟩

end Angles
end FreeNet.Distributed.Twelve
