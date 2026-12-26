import SolverSampleShellTemplate

noncomputable section
namespace TriangleTree.Book.Jacket
open SaddleShell
open scoped Classical
open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open Comparisons Comparisons.Wing FanSample Layout Spread
set_option maxHeartbeats 340000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 512

variable {k : ℕ} {I : SingleCut.Instance k} {μ : ℝ}

structure Linked {n m : ℕ} (X : Profile n μ) (Y : Profile m μ)
    (i : Fin (n+1)) (j : Fin (m+1)) (b rev : Bool) (φ : ℝ) : Prop where
  joint : Joint X.E Y.E (X.K i) (Y.K j) μ φ b
  zip : ∀ p z, Block.mark X i p z = Block.mark Y j (parameter rev p) z

namespace Linked
variable {n m : ℕ} {X : Profile n μ} {Y : Profile m μ}
  {i : Fin (n+1)} {j : Fin (m+1)} {b rev : Bool} {φ : ℝ}

theorem contact (r : Linked X Y i j b rev φ) :
    Block.solid X ∩ Block.solid Y ⊆ Block.wall X i :=
  Joint.contact (A:=X) (C:=Y) (i:=i) (j:=j) r.joint

theorem reverse (r : Linked X Y i j b rev φ) : Linked Y X j i b rev φ := by
  refine ⟨r.joint.reverse, ?_⟩
  intro p z
  rw [r.zip]
  cases rev <;> simp [parameter]

theorem of_matched {A : Mounted n} {C : Mounted m}
    {s : Fin (n+1) → ℝ} {t : Fin (m+1) → ℝ}
    {x : A.shape.Fits μ} {y : C.shape.Fits μ}
    {h : Polygon.Bounded μ s} {g : Polygon.Bounded μ t}
    (l : A.Register C i j b rev φ)
    (r : Aperture μ φ)
    (d : Matched (A.shape.sides s) (C.shape.sides t) i j b rev (offset μ φ)) :
    Linked (A.add x s h) (C.add y t g) i j b rev φ := ⟨l.joint r d,l.zip r d⟩

end Linked

namespace Template
variable (M : Template I) (f : M.Fits μ)

theorem seam_linked :
    Linked (M.wrap f).L (M.wrap f).R (M.wrap f).left.base
      (M.wrap f).right.base false true M.φ :=
  (Linked.of_matched (x:=f.R) (y:=f.L)
    (h:=right_bound (orderR I) _ f.seam f.cols)
    (g:=left_bound (orderL I) (orderR I) _ _ _ f.L f.R f.seam f.rows)
    M.seam f.seam (Spread.spine (orderL I) (orderR I) _ _ _ _ f.L f.R f.seam)).reverse

theorem row_linked (i : A I) :
    Linked (M.wrap f).L ((M.wrap f).rows i) ((M.wrap f).left.atEdge i) 0 true false (M.ψ i) := by
  apply Linked.of_matched (x:=f.L) (y:=f.row i)
    (h:=left_bound (orderL I) (orderR I) _ _ _ f.L f.R f.seam f.rows)
    (g:=fan_bound _ _ ((support .left (orderL I)).atSide (some i)) true f.L (f.row i) (f.rows i))
    (M.rows i) (f.rows i)
  apply Spread.blade _ _ _ true f.L (f.row i) (f.rows i)
  · rw [Spread.left,paint_hinge]; rfl
  exact fun f => ordinaryL _ _ _ _ _ _ f _ _

theorem col_linked (j : B I) :
    Linked (M.wrap f).R ((M.wrap f).cols j) ((M.wrap f).right.atEdge j) 0 false true (M.χ j) := by
  apply Linked.of_matched (x:=f.R) (y:=f.col j)
    (h:=right_bound (orderR I) _ f.seam f.cols)
    (g:=fan_bound _ _ ((support .right (orderR I)).atSide (some j)) false f.R (f.col j) (f.cols j))
    (M.cols j) (f.cols j)
  apply Spread.blade _ _ _ false f.R (f.col j) (f.cols j)
  · rw [Spread.right,paint_hinge]; rfl
  exact fun f => ordinaryR _ _ _ f _ _

#print axioms seam_linked
#print axioms row_linked
#print axioms col_linked
end Template
end TriangleTree.Book.Jacket
