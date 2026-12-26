import SolverSpineAngle
import SolverWingRays
import KinematicConvex

noncomputable section
namespace TriangleTree.Blade
open SaddleShell (Point)
open SaddleKin (V point)
open Book.Spine

theorem ip_swap (p q : Point) : ip p q = ip q p := by unfold ip; ring

theorem ip_scale (a : ℝ) (p q : Point) : ip (a • p) q = a * ip p q := by
  simp [ip,Prod.smul_fst,Prod.smul_snd]
  ring

theorem ip_sum (p q z : Point) : ip (p+q) z = ip p z + ip q z := by
  simp [ip]
  ring

theorem gram (e n p q : Point) : ip (wedge e n) (wedge p q) =
    ip e p * ip n q - ip e q * ip n p := by
  unfold ip wedge
  ring

structure Frame where
  e : Point
  n : Point
  unit_e : Book.Spine.sq e = 1
  unit_n : Book.Spine.sq n = 1
  orthogonal : ip e n = 0

namespace Frame
variable (A : Frame)

def b := wedge A.e A.n

def read (p : Point) : V := ⟨ip A.e p,ip A.n p,ip A.b p⟩

def place (x : V) : Point := x.x • A.e + x.y • A.n + x.z • A.b

theorem unit_b : Book.Spine.sq A.b = 1 := by
  change area A.e A.n = 1
  rw [lagrange,A.unit_e,A.unit_n,A.orthogonal]
  norm_num

theorem orth_e : ip A.b A.e = 0 := by unfold b ip wedge; ring

theorem orth_n : ip A.b A.n = 0 := by unfold b ip wedge; ring

theorem first : A.read A.e = ⟨1,0,0⟩ := by
  have g : ip A.e A.e = 1 := A.unit_e
  rw [read,g,ip_swap A.n,A.orthogonal,A.orth_e]

theorem recover (p : Point) : A.place (A.read p) = p := by
  have r := resolve A.e A.n A.b p
  have h : ip A.b (wedge A.e A.n) = 1 := A.unit_b
  have e : ip A.e A.e = 1 := A.unit_e
  have n : ip A.n A.n = 1 := A.unit_n
  rw [h,one_smul,b,gram,gram,e,n,A.orthogonal,ip_swap A.n A.e,A.orthogonal,
    zero_mul,mul_zero,one_mul,mul_one,sub_zero,sub_zero,add_comm (_ • A.n)] at r
  exact r.symm

theorem norm (p : Point) : SaddleKin.sq (A.read p) = Book.Spine.sq p := by
  have g := congrArg (fun q => ip q p) (A.recover p)
  change ip (A.place (A.read p)) p = Book.Spine.sq p at g
  rw [place,ip_sum,ip_sum,ip_scale,ip_scale,ip_scale] at g
  exact g

theorem read_scaled (a : ℝ) (p : Point) : A.read (a • p) = SaddleKin.sm a (A.read p) := by
  ext <;> simp [read,SaddleKin.sm,ip,Prod.smul_fst,Prod.smul_snd] <;> ring

theorem difference (p q : Point) :
    A.read (p-q) = SaddleKin.sub (A.read p) (A.read q) := by
  ext <;> simp [read,SaddleKin.sub,ip] <;> ring

end Frame
end TriangleTree.Blade
