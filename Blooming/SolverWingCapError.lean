import DividerPoseLocal
import SolverWingScale

noncomputable section
namespace TriangleTree
open SaddleKin
set_option maxHeartbeats 450000

namespace Scale

open SaddleKin SaddleMount.DividerPose
open SaddleMount.Pair (abs_prod)

structure Capped (m : ℝ) (v : V) : Prop where
  x : |v.x| ≤ m
  y : |v.y| ≤ m
  z : |v.z| ≤ m

namespace Capped
variable {v w d : V} {k m a : ℝ}

theorem cross (h : Capped m v) (b : UnitBox d) : Capped (2*m) (SaddleKin.cross d v) := by
  have aux {x y z t : ℝ} (e : |x| ≤ 1) (f : |y| ≤ m) (g : |z| ≤ 1) (l : |t| ≤ m) :
      |x*y-z*t| ≤ 2*m := by
    apply (abs_sub _ _).trans
    linarith only [abs_prod e f,abs_prod g l]
  exact ⟨aux b.y h.z b.z h.y,aux b.z h.x b.x h.z,aux b.x h.y b.y h.x⟩

theorem scale (h : Capped m v) (t : |a| ≤ k) : Capped (k*m) (sm a v) :=
  ⟨abs_prod t h.x,abs_prod t h.y,abs_prod t h.z⟩

theorem sum (h : Capped m v) (u : Capped k w) : Capped (m+k) (SaddleKin.add v w) :=
  ⟨(abs_add_le _ _).trans (add_le_add h.x u.x),(abs_add_le _ _).trans (add_le_add h.y u.y),
    (abs_add_le _ _).trans (add_le_add h.z u.z)⟩

theorem lift (h : Capped m v) (t : m ≤ k) : Capped k v :=
  ⟨h.x.trans t,h.y.trans t,h.z.trans t⟩

theorem perturb (h : Capped m v) (b : UnitBox d)
    (u : |U d a| ≤ k) (t : |SaddleKin.B d a| ≤ k) (o p : V) :
    Capped (6*k*m)
      (SaddleKin.sub (turn d o a (SaddleKin.add p v)) (SaddleKin.add (turn d o a p) v)) := by
  have f := h.cross b
  have g := (f.scale u).sum ((f.cross b).scale t)
  rw [show k*(2*m)+k*(2*(2*m)) = 6*k*m by ring] at g
  convert g using 1
  ext <;> simp only [turn,transform,SaddleKin.cross,SaddleKin.add,SaddleKin.sub,sm] <;> ring

#print axioms perturb
end Capped
end Scale
end TriangleTree
