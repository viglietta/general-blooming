import SolverBookHingeSpin
import SolverBookHingePower
import SolverSampleStage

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

namespace Grid
open SaddleKin (V coords)
open Attach
open TriangleTree.Blade.Joint (ContinuousAtPoints)
variable {r δ q θ : ℝ}

open Real

namespace Mount
open Junction

variable {n m i N : ℕ} {P : V}
  {E F : Type} [Fintype E] [Fintype F] (G : Incidence E n) (S : Space r n)
  (d : SaddleKin.Side) (h : i < n)
  {Y : Fin (m+3) → V} (u : Ready G S d i Y) (Z : Placement)
  {l : ℕ} {U : Fin (l+1) → Point} {a c : V} (D : Base r a c)
  (w : Clear.Order.strict d U) (p : 2 ≤ l) (k : Fin (l+1))
  (z : ∀ j, Front.depth r (SaddleKin.point (U j)) = 0)
  (a' : Stitched (above d) U k Y)

include z a' in
theorem sections (T : Space r N) (A : Incidence F N)
    (st : ∀ j, U j ∈ deck G S T d A) (q s t : ℝ) :
    Turns (D.support (D.board p w) Z (above d)).E (fitted G S d h u Z q).E
      ((D.board p w).normal k s) ((shape G S d h u).normal 0 t) (above d)
      (Front.inclination d (barAt G S d h) q) := by
  refine pivot D (good G S d h) Z (above d)
    (first_zero G S d h u D w p k z a' false)
    (first_zero G S d h u D w p k z a' true) ?_
    (on_hinge G S d h u (level_at d k z a' false) (level_at d k z a' true)) _ _ _
  unfold firstAt Basis.view
  rw [D.place p w _ (z _)]
  exact inside_at G S d h (P:=SaddleKin.point (U (k-1))) T A (st _)

end Mount

namespace Source
variable (X : Source I r δ) (f : X.model.Fits μ)
    (v : Blade I → ℝ) (θ : ℝ)

def phaseL (i : A I) :=
  Front.inclination .left (Mount.barAt (rows I) X.S .left (orderL I i).isLt) (v (.inl i))

def phaseR (j : B I) :=
  Front.inclination .right (Mount.barAt (cols I) X.T .right (orderR I j).isLt) (v (.inr j))

theorem spine_sections :
    Turns X.model.R.E (X.track v θ).L
      ((X.model.wrap f).R.K (X.model.wrap f).right.base)
      ((X.model.wrap f).L.K (X.model.wrap f).left.base) false θ :=
  X.base.pivot X.west_facing X.east_facing _ _ θ

theorem row_sections (i : A I) :
    Turns (X.track v θ).L ((X.track v θ).U i)
      ((X.model.wrap f).L.K ((X.model.wrap f).left.atEdge i))
      (((X.model.wrap f).rows i).K 0) true (X.phaseL v i) :=
  Mount.sections (rows I) X.S .left (orderL I i).isLt (X.on_row i)
    (Clear.opened X.base.back θ) X.base X.west_order (by omega) (rowAxis i)
    (fun j => (X.west_in j).level) (X.west_stitch i) X.T (cols I)
    X.west_deck (v (.inl i)) _ _

theorem col_sections (j : B I) :
    Turns X.model.R.E ((X.track v θ).V j)
      ((X.model.wrap f).R.K ((X.model.wrap f).right.atEdge j))
      (((X.model.wrap f).cols j).K 0) false (X.phaseR v j) :=
  Mount.sections (cols I) X.T .right (orderR I j).isLt (X.on_col j)
    Clear.unaltered X.base X.east_order (by omega) (colAxis j)
    (fun i => (X.east_in i).level) (X.east_stitch j) X.S (rows I)
    X.east_deck (v (.inr j)) _ _

theorem left_flat (i : A I) : X.phaseL (Clear.finish X.S X.T) i = π :=
  (Mount.good (rows I) X.S .left (orderL I i).isLt).flat_angle

theorem right_flat (j : B I) : X.phaseR (Clear.finish X.S X.T) j = π :=
  (Mount.good (cols I) X.T .right (orderR I j).isLt).flat_angle

def drive (a : Clear.Stage X.S X.T v) (l : X.φ ≤ θ) (h : θ ≤ π)
    (e : θ = X.φ ∨ v = Clear.finish X.S X.T) :
    Template.Track.Powered (X.track v θ) X.model f where
  θ := θ
  ψ := X.phaseL v
  χ := X.phaseR v
  links := X.bonded f v θ
  spine := X.spine_sections f v θ
  row := X.row_sections f v θ
  col := X.col_sections f v θ
  base := open_spine f.seam X.pos.le l h
  west i := open_blade (f.rows i) (Mount.good (rows I) X.S .left (orderL I i).isLt)
    (a.limits (.inl i)).1 (a.limits (.inl i)).2
  east j := open_blade (f.cols j) (Mount.good (cols I) X.T .right (orderR I j).isLt)
    (a.limits (.inr j)).1 (a.limits (.inr j)).2
  order := by
    rcases e with rfl|rfl
    · exact .inl rfl
    exact .inr X.left_flat
  first := spine_reserve f.seam X.pos.le l h
  second i := blade_reserve (f.rows i) (Mount.good (rows I) X.S .left (orderL I i).isLt)
    (a.limits (.inl i)).1 (a.limits (.inl i)).2
  third j := blade_reserve (f.cols j) (Mount.good (cols I) X.T .right (orderR I j).isLt)
    (a.limits (.inr j)).1 (a.limits (.inr j)).2

#print axioms drive
end Source
end Grid
end TriangleTree.Book.Jacket
