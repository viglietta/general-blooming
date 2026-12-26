import SolverFanMeasured
import SolverWingCarry

noncomputable section
namespace TriangleTree.Blade
open SaddleShell (Point)
open SaddleKin (V)
open Crossing Scale

private theorem pullback (A : Frame) (a q : Point) (x y : V)
    (h : A.place y = q-a) :
    A.read (q + A.place (SaddleKin.sub x y) - a) = x := by
  have k (z : Point) : q + z - a = q - a + z := by rw [add_comm q,add_sub_assoc,add_comm z]
  rw [k,← Frame.place_difference,← h,
    add_comm (A.place y),sub_add_cancel,A.read_place]

variable {m : ℕ} (P Q : Pose m)

def Pose.pull (b : Bool) (i : Fin (m+1)) : V :=
  signed b (Q.frame.place (SaddleKin.sub (P.rays.v i.val) (Q.rays.v i.val)))

theorem Pose.pull_eq (b : Bool) (i : Fin (m+1)) :
    P.pull Q b i = toWorld (signed b Q.frame.e) (signed b Q.frame.n)
      (signed b Q.frame.b) (SaddleKin.sub (P.rays.v i.val) (Q.rays.v i.val)) :=
  Q.frame.signed_place _ _

theorem Pose.pull_sample (b : Bool) (i : Fin (m+1)) :
    P.carry Q (Q.sample i + orient b (P.pull Q b i)) = P.sample i := by
  have g : slot m i.val = i := Fin.ext (slot_val (Nat.le_of_lt_succ i.isLt))
  have p := P.recover i.val
  have q := Q.recover i.val
  rw [g] at p q
  rw [carry,pull,orient_signed,pullback Q.frame Q.apex (Q.sample i) _ _ q,p,
    add_comm P.apex,sub_add_cancel]

theorem Chain.pull (C D : Chain m) (b : Bool) (i : Fin m) :
    C.face i.succ = transport (C.pose.placement D.pose) (moved (D.face i.succ) b
      (C.pose.pull D.pose b i.castSucc) (C.pose.pull D.pose b i.succ)) := by
  rw [C.pair,D.pair]
  change Face.mk _ _ _ = Face.mk (C.pose.carry D.pose D.pose.apex)
    (C.pose.carry D.pose (D.pose.sample i.castSucc +
      orient b (C.pose.pull D.pose b i.castSucc)))
    (C.pose.carry D.pose (D.pose.sample i.succ +
      orient b (C.pose.pull D.pose b i.succ)))
  rw [Pose.carry_apex,Pose.pull_sample,Pose.pull_sample]

end TriangleTree.Blade
