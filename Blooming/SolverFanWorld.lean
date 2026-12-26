import SolverFanEnergy
import SolverWingWorld

noncomputable section
namespace TriangleTree.Blade
open SaddleShell (Point)
open SaddleKin (V point)

theorem Frame.place_difference (A : Frame) (x y : V) :
    A.place x - A.place y = A.place (SaddleKin.sub x y) := by
  ext <;> simp [place,SaddleKin.sub,Prod.smul_fst,Prod.smul_snd] <;> ring

theorem Frame.physical (A : Frame) (v : V) :
    point (A.place v) = Scale.toWorld (point A.e) (point A.n) (point A.b) v := by
  ext <;> simp [place,point,Scale.toWorld,SaddleKin.add,SaddleKin.sm,
    Prod.smul_fst,Prod.smul_snd]

variable {m : ℕ} (P Q : Pose m)

def Pose.carry (x : Point) :=
  P.apex + P.frame.place (Q.frame.read (x-Q.apex))

theorem Pose.carry_apex : P.carry Q Q.apex = P.apex := by
  simp [carry,Frame.place,Frame.read,Book.Spine.ip]

theorem Pose.carry_sample (i : ℕ) :
    P.carry Q (Q.sample (slot m i)) = P.apex + P.frame.place (Q.rays.v i) := rfl

theorem Pose.delta (i : ℕ) :
    point (P.sample (slot m i) - P.carry Q (Q.sample (slot m i))) =
      Scale.toWorld (point P.frame.e) (point P.frame.n) (point P.frame.b)
        (SaddleKin.sub (P.rays.v i) (Q.rays.v i)) := by
  rw [Pose.carry_sample,← sub_sub,← P.recover,P.frame.place_difference,Frame.physical]

variable {P Q}

theorem Rigid.head (h : Rigid P Q) :
    P.carry Q (Q.sample 0) = P.sample 0 := by
  have e := P.carry_sample Q 0
  rw [slot_start,Q.rays.head,← h.rays.radius,← P.rays.head,P.recover,
    slot_start,add_comm P.apex,sub_add_cancel] at e
  exact e

structure Reference (Q : Pose m) : Prop where
  flat : ∀ i, (Q.rays.v i).z = 0
  order : ∀ i < m, (Q.rays.unit i).y ≤ (Q.rays.unit (i+1)).y

theorem Rigid.world {r T u H : ℝ} {i : ℕ} (h : Rigid P Q) (plane : Reference Q)
    (k : Scale.Regime r T u H (P.rays.r i) (Q.rays.fan.span m) (P.rays.fan.energy T m))
    (hi : i ≤ m) (small : Q.rays.fan.span m ≤ 1)
    (hu : |u| ≤ 2) (large : 1 ≤ H)
    (axes : Scale.Axes r H (point P.frame.e) (point P.frame.n) (point P.frame.b)) :
    Scale.Deflection r H (u*P.rays.fan.energy T i)
      (point (P.sample (slot m i) - P.carry Q (Q.sample (slot m i)))) := by
  rw [Pose.delta]
  exact Scale.displacement k h.rays hi small plane.flat plane.order hu large axes

end TriangleTree.Blade
