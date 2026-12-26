import SolverBookHingeCarry

noncomputable section
namespace TriangleTree.Book.Jacket
open SaddleShell
open scoped Classical
open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open Comparisons Comparisons.Wing FanSample Layout Spread
set_option maxHeartbeats 200000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 512

variable {k : ℕ} {I : SingleCut.Instance k} {μ : ℝ}
open HingeTurn

namespace Mounted
open Joint Polygon

variable {n m : ℕ} {b rev : Bool} {φ : ℝ}
  {A : Mounted n} {C : Mounted m} {u : Fin (n+1)} {v : Fin (m+1)}
  {s : Fin (n+1) → ℝ} {t : Fin (m+1) → ℝ}
  {x : A.shape.Fits μ} {y : C.shape.Fits μ}
  {h : Bounded μ s} {g : Bounded μ t}

theorem Register.arm (l : A.Register C u v b rev φ)
    (r : Aperture μ φ)
    (d : Spread.Matched (A.shape.sides s) (C.shape.sides t) u v b rev (offset μ φ)) :
    Arm (A.add x s h) (C.add y t g) u v b rev φ := by
  refine ⟨l.joint r d,d,?_⟩
  intro f
  rw [base,base]
  exact l.tips f

def swap (A : Mounted n) (F : Placement) : Mounted n := ⟨A.shape,F⟩

theorem base_at (A : Mounted n) (x : A.shape.Fits μ) (s : Fin (n+1) → ℝ)
    (h : Bounded μ s) (F : Placement) (u : Fin (n+1)) (f : Bool) :
    F.f (tip (A.add x s h) u f 0) = (A.swap F).pin u f :=
  base (A:=A.swap F) (x:=x) (s:=s) (h:=h) (u:=u) (b:=f)

theorem line_up {F B : Placement}
    (a : ∀ f, (A.swap F).pin u (xor rev f) = (C.swap B).pin v f) :
    aligned (A.add x s h) (C.add y t g) u v rev F B := by
  intro f
  rw [base_at,base_at]
  exact a f

end Mounted

namespace Template
variable (M : Template I) (f : M.Fits μ)

theorem spineArm :
    Arm (M.wrap f).R (M.wrap f).L (M.wrap f).right.base
      (M.wrap f).left.base false true M.φ :=
  M.seam.arm (x:=f.R) (y:=f.L)
    (h:=right_bound (orderR I) _ f.seam f.cols)
    (g:=left_bound (orderL I) (orderR I) _ _ _ f.L f.R f.seam f.rows)
    f.seam (Spread.spine (orderL I) (orderR I) _ _ _ _ f.L f.R f.seam)

theorem rowArm (i : A I) :
    Arm (M.wrap f).L ((M.wrap f).rows i) ((M.wrap f).left.atEdge i) 0 true false (M.ψ i) := by
  apply (M.rows i).arm (x:=f.L) (y:=f.row i)
    (h:=left_bound (orderL I) (orderR I) _ _ _ f.L f.R f.seam f.rows)
    (g:=fan_bound _ _ ((support .left (orderL I)).atSide (some i)) true f.L (f.row i) (f.rows i))
    (f.rows i)
  apply Spread.blade _ _ _ true f.L (f.row i) (f.rows i)
  · rw [Spread.left,paint_hinge]; rfl
  exact fun f => ordinaryL _ _ _ _ _ _ f _ _

theorem colArm (j : B I) :
    Arm (M.wrap f).R ((M.wrap f).cols j) ((M.wrap f).right.atEdge j) 0 false true (M.χ j) := by
  apply (M.cols j).arm (x:=f.R) (y:=f.col j)
    (h:=right_bound (orderR I) _ f.seam f.cols)
    (g:=fan_bound _ _ ((support .right (orderR I)).atSide (some j)) false f.R (f.col j) (f.cols j))
    (f.cols j)
  apply Spread.blade _ _ _ false f.R (f.col j) (f.cols j)
  · rw [Spread.right,paint_hinge]; rfl
  exact fun f => ordinaryR _ _ _ f _ _

#print axioms spineArm
#print axioms rowArm
#print axioms colArm
end Template
end TriangleTree.Book.Jacket
