import SolverFanWorld
import ShellChart

noncomputable section
namespace TriangleTree.Blade
open SaddleShell (Point Placement sqDist mix3)
open Book.Spine (ip square)
open SaddleKin (V)

theorem Frame.read_place (A : Frame) (v : V) : A.read (A.place v) = v := by
  have e : ip A.e A.e = 1 := A.unit_e
  have n : ip A.n A.n = 1 := A.unit_n
  have b : ip A.b A.b = 1 := A.unit_b
  have g : ip A.n A.e = 0 := (ip_swap _ _).trans A.orthogonal
  have h : ip A.e A.b = 0 := (ip_swap _ _).trans A.orth_e
  have k : ip A.n A.b = 0 := (ip_swap _ _).trans A.orth_n
  rw [read,ip_swap A.e,ip_swap A.n,ip_swap A.b]
  ext <;> simp [place,ip_sum,ip_scale,e,n,b,g,h,k,A.orth_e,A.orth_n,A.orthogonal]

variable {m : ℕ} (P Q : Pose m)

theorem Pose.carry_difference (x y : Point) :
    P.carry Q x - P.carry Q y = P.frame.place (Q.frame.read (x-y)) := by
  rw [carry,carry,add_sub_add_left_eq_sub,Frame.place_difference,
    ← Frame.difference,sub_sub_sub_cancel_right]

theorem Pose.carry_rigid (x y : Point) :
    sqDist (P.carry Q x) (P.carry Q y) = sqDist x y := by
  rw [← square,carry_difference,← P.frame.norm,Frame.read_place,Q.frame.norm,square]

theorem Frame.place_scaled (A : Frame) (t : ℝ) (v : V) :
    A.place (SaddleKin.sm t v) = t • A.place v := by
  rw [place,place,smul_add,smul_add,smul_smul,smul_smul,smul_smul]
  rfl

theorem mix_offset (x y : Point) (t : ℝ) : mix3 x y t - x = t • (y-x) := by
  ext <;> simp [mix3,Prod.smul_fst,Prod.smul_snd] <;> ring

theorem Pose.carry_mix (x y : Point) (t : ℝ) :
    P.carry Q (mix3 x y t) = mix3 (P.carry Q x) (P.carry Q y) t := by
  have g : P.carry Q (mix3 x y t) - P.carry Q x =
      mix3 (P.carry Q x) (P.carry Q y) t - P.carry Q x := by
    rw [carry_difference,mix_offset,mix_offset,carry_difference,Frame.read_scaled,
      Frame.place_scaled]
  simpa only [sub_add_cancel] using congrArg (fun p => p + P.carry Q x) g

theorem Pose.carry_cont : Continuous (P.carry Q) := by
  unfold carry Frame.place Frame.read ip
  fun_prop

def Pose.placement : Placement where
  f := P.carry Q
  cont := P.carry_cont Q
  rigid := P.carry_rigid Q
  affine := P.carry_mix Q

end TriangleTree.Blade
