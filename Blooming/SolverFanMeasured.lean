import SolverFanSigned

noncomputable section
namespace TriangleTree.Blade
open SaddleShell (Point)
open SaddleKin (V)
open Scale Crossing

private theorem resolveOffset (A : Frame) (b : Bool) (x y : V) (a s t : Point)
    (p : A.place x = s-a) (q : t = a+A.place y) :
    signed b (s-t) = toWorld (signed b A.e) (signed b A.n) (signed b A.b)
      (SaddleKin.sub x y) := by
  rw [q,← sub_sub,← p,A.place_difference,A.signed_place]

private theorem pair_move (a l h u v : Point) (b : Bool) :
    Face.mk a l h = moved (Face.mk a u v) b (signed b (l-u)) (signed b (h-v)) := by
  have g (x y : Point) : x + (y-x) = y := by rw [add_comm,sub_add_cancel]
  simp only [moved,orient_signed,g]

variable {m : ℕ} (P Q : Pose m)

def Pose.offset (b : Bool) (i : Fin (m+1)) :=
  signed b (P.sample i - P.carry Q (Q.sample i))

theorem Pose.offset_eq (b : Bool) (i : Fin (m+1)) :
    P.offset Q b i = toWorld (signed b P.frame.e) (signed b P.frame.n)
      (signed b P.frame.b) (SaddleKin.sub (P.rays.v i.val) (Q.rays.v i.val)) := by
  have h : slot m i.val = i := Fin.ext (slot_val (Nat.le_of_lt_succ i.isLt))
  have g := P.carry_sample Q i.val
  have k := P.recover i.val
  rw [h] at g k
  exact resolveOffset P.frame b (P.rays.v i.val) (Q.rays.v i.val) P.apex (P.sample i)
    (P.carry Q (Q.sample i)) k g

def Pose.referenceFace (i : Fin m) : Face :=
  ⟨P.apex,P.carry Q (Q.sample i.castSucc),P.carry Q (Q.sample i.succ)⟩

theorem Chain.measured (C D : Chain m) (b : Bool) (i : Fin m) :
    C.face i.succ = moved (C.pose.referenceFace D.pose i) b
      (C.pose.offset D.pose b i.castSucc) (C.pose.offset D.pose b i.succ) := by
  rw [C.pair]
  exact pair_move C.pose.apex (C.pose.sample i.castSucc) (C.pose.sample i.succ)
    (C.pose.carry D.pose (D.pose.sample i.castSucc))
    (C.pose.carry D.pose (D.pose.sample i.succ)) b

end TriangleTree.Blade
