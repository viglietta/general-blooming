import SolverFanTolerance
import FiniteDrawing

noncomputable section
namespace TriangleTree.Blade.Joint.Error
open SaddleShell (Point sqDist)
open Book.Spine (ip wedge sq_ge sq_smul square)
open FreeNet.Distributed.Twelve.Hinge (X Y Z Rigid)
set_option maxHeartbeats 360000

def ray (g : Point → Point) (p : Point) := g p - g 0
def tilt (g : Point → Point) := ray g (Z 1) - Z 1

variable {g : Point → Point} {s t ε : ℝ}

theorem ray_ip (k : FreeNet.Distributed.Twelve.Hinge.Rigid g) (p q : Point) : ip (ray g p) (ray g q) = ip p q := by
  have h := SaddleShell.Crease.polarization (g p) (g q) (g 0)
  rw [k,k,k] at h
  have u := SaddleShell.Crease.polarization p q 0
  change 2 * ip (ray g p) (ray g q) = _ at h
  change 2 * ip (p-0) (q-0) = _ at u
  rw [sub_zero,sub_zero] at u
  linarith only [h,u]

theorem expansion (k : FreeNet.Distributed.Twelve.Hinge.Rigid g) (p : Point) :
    ray g p = p.1 • ray g X + p.2.1 • ray g Y + p.2.2 • ray g (Z 1) := by
  let v := p.1 • ray g X + p.2.1 • ray g Y + p.2.2 • ray g (Z 1)
  let d := ray g p - v
  have e (x : Point) : ip d (ray g x) = 0 := by
    simp only [d,v,ip_sub,ip_sum,ip_scale,ray_ip k]
    simp [ip]
  have z : ip v d = 0 := by
    unfold v
    rw [ip_sum,ip_sum,ip_scale,ip_scale,ip_scale,
      ip_swap (ray g X),ip_swap (ray g Y),ip_swap (ray g (Z 1)),e,e,e]
    ring
  have w : ip d d = 0 := by
    change ip (ray g p - v) d = 0
    rw [ip_sub,ip_swap (ray g p),e,z,sub_zero]
  apply FiniteDrawing.equal
  rw [← square]
  exact w

theorem axial (k : FreeNet.Distributed.Twelve.Hinge.Rigid g) (x : ℝ) :
    g (Z x) - Z x = g 0 + x • tilt g := by
  have e := expansion k (Z x)
  simp only [Z,zero_smul,zero_add,ray] at e
  have h : x • Z 1 = Z x := by ext <;> simp [Z]
  rw [tilt,smul_sub,h]
  change g (Z x) - Z x = g 0 + (x • (g (Z 1) - g 0) - Z x)
  rw [← e,← add_sub_assoc,add_comm (g 0),sub_add_cancel]

theorem pinned (k : FreeNet.Distributed.Twelve.Hinge.Rigid g) (ne : s ≠ t)
    (a : Close (g (Z s) - Z s) ε) (b : Close (g (Z t) - Z t) ε) :
    let δ := (ε+ε)/|s-t|
    Close (tilt g) δ ∧ Close (g 0) (ε+|s| * δ) := by
  have v := a.sub b
  rw [axial k,axial k,add_sub_add_left_eq_sub,← sub_smul] at v
  have z := Close.of_scaled (sub_ne_zero.mpr ne) v
  have w := a.sub (z.scale s)
  rw [axial k,add_sub_cancel_right] at w
  exact ⟨z,w⟩

#print axioms pinned
end TriangleTree.Blade.Joint.Error
