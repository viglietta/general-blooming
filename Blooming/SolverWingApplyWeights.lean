import SolverWingApply

noncomputable section
namespace TriangleTree.Crossing
open SaddleMount.DividerSolve
set_option maxHeartbeats 500000

open SaddleKin
namespace Weights

def applyV (w : Weights) (p q s : V) :=
  SaddleKin.add (SaddleKin.add (sm w.a p) (sm w.b q)) (sm (1-w.a-w.b) s)

theorem action (w : Weights) (p q s : V) (b : Bool) :
    (Face.mk (orient b p) (orient b q) (orient b s)).atPoint w =
      orient b (applyV w p q s) := by
  cases b <;> ext <;> simp [Face.atPoint,orient,applyV,SaddleKin.add,sm]
  ring

theorem plane (w : Weights) (p q s : V) {i a k : ℝ}
    (fp : p.x = i + a*p.y+k*p.z)
    (fq : q.x = i + a*q.y+k*q.z)
    (fs : s.x = i + a*s.y+k*s.z) :
    let z := applyV w p q s
    z.x = i + a*z.y + k*z.z := by
  simp only [applyV,SaddleKin.add,sm,fp,fq,fs]
  ring

theorem incline (w : Weights) (p q s : V) {v u z t : ℝ}
    (fq : q.z = z + t*(q.y-v)) (fs : s.z = z + t*(s.y-v))
    (fy : (applyV w p q s).y = v+u) :
    (applyV w p q s).z = z + t*u + (p.z-(z+t*(p.y-v)))*w.a := by
  simp only [applyV,SaddleKin.add,sm,fq,fs] at fy ⊢
  linear_combination t * fy

#print axioms incline
end Weights
end TriangleTree.Crossing
