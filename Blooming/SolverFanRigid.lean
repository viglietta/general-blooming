import SolverFanPose

noncomputable section
namespace TriangleTree.Blade
open SaddleShell (Point sqDist)
open Book.Spine
variable {m : ℕ}

structure Rigid (P Q : Pose m) : Prop where
  radius : ∀ i, sqDist (P.sample i) P.apex = sqDist (Q.sample i) Q.apex
  adjacent : ∀ i : Fin m, sqDist (P.sample i.succ) (P.sample i.castSucc) =
    sqDist (Q.sample i.succ) (Q.sample i.castSucc)

variable {P Q : Pose m}

theorem Rigid.rays (g : Rigid P Q) : P.rays.rigid Q.rays := by
  constructor
  · intro i
    rw [Pose.radius,Pose.radius,g.radius]
  intro i
  rw [Pose.chord,Pose.chord]
  by_cases hi : i < m
  · let j : Fin m := ⟨i,hi⟩
    rw [show slot m (i+1) = j.succ from Fin.ext (slot_val hi),
      show slot m i = j.castSucc from Fin.ext (slot_val hi.le)]
    exact g.adjacent j
  · have h := le_of_not_gt hi
    rw [slot_end (h.trans (Nat.le_succ i)),slot_end h]
    simp [sqDist]

theorem Rigid.chords (g : Rigid P Q) : P.rays.fan.chord = Q.rays.fan.chord :=
  g.rays.chords

end TriangleTree.Blade
