import SolverSampleShellLine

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

open Growth Growth.Cover Output Set
open TriangleTree.Blade.Joint (Corner)
open FanSample.Deck (vertices)
set_option synthInstance.maxHeartbeats 100000

namespace Bay
variable {n : ℕ}

theorem away_link (i : Fin n ⊕ Bool) : Border.right i ≠ link n := by
  intro e
  have w := congrArg Fin.val e
  rcases i with i|(_|_) <;> dsimp [link,Border.right,Border.odd] at w <;> omega

end Bay

namespace Template
variable (M : Template I) (f : M.Fits μ) {P : Point}

theorem cap_carries (i : Piece I) (z : ℝ) (g : z = 0 ∨ z = 1)
    (h : P ∈ convexHull ℝ (vertices ((M.wrap f).byPiece z i))) :
    (Bay.station (M.wrap f) (Bay.cover i)).carries P := by
  rcases i with (i|j)|(a|b)
  · exact Station.cap_face (C:=(M.wrap f).rows i.1) (B:=none)
      (Fill.rays (by omega)) i.2 g h
  · exact Station.cap_face (C:=(M.wrap f).cols j.1) (B:=none)
      (Fill.rays (by omega)) j.2 g h
  · exact Station.cap_face (C:=(M.wrap f).L) (B:=none)
      (Fill.hubs .left (Casing.left_size I)) a g h
  exact Station.cap_face (C:=(M.wrap f).R) (B:=some (link _))
    (Fill.hubs .right (right_size I)) b g h

theorem row_carries (i : A I) (x : RailEnd (rowTurns i)) (j : Fin 2)
    (h : P ∈ convexHull ℝ (vertices (Block.strip ((M.wrap f).rows i) (Bay.hook x) j))) :
    (Bay.station (M.wrap f) (.row i (some x))).carries P :=
  Station.wall_face (C:=(M.wrap f).rows i) (B:=none) (m:=some (true,Bay.hook x))
    (Bay.hook x) j (fun _ => mark_blade (b:=true) M.L.shape (M.row i).shape
      ((support .left (orderL I)).atSide (some i)) f.L (f.row i) (f.rows i) _ (Bay.hook_ne x)) h

theorem col_carries (i : B I) (x : RailEnd (colTurns i)) (j : Fin 2)
    (h : P ∈ convexHull ℝ (vertices (Block.strip ((M.wrap f).cols i) (Bay.hook x) j))) :
    (Bay.station (M.wrap f) (.col i (some x))).carries P :=
  Station.wall_face (C:=(M.wrap f).cols i) (B:=none) (m:=some (false,Bay.hook x))
    (Bay.hook x) j (fun _ => mark_blade (b:=false) M.R.shape (M.col i).shape
      ((support .right (orderR I)).atSide (some i)) f.R (f.col i) (f.cols i) _ (Bay.hook_ne x)) h

theorem rim_carries (p : Outer I) (j : Fin 2)
    (h : P ∈ convexHull ℝ (vertices ((M.wrap f).rim p j))) :
    (Bay.station (M.wrap f) (Bay.outer p)).carries P := by
  rcases p with ((i|j')|(i|j'))|(i|j')
  · exact M.row_carries f i.1 (.inl i.2) j h
  · exact M.col_carries f j'.1 (.inl j'.2) j h
  · exact M.row_carries f i (.inr ()) j h
  · exact M.col_carries f j' (.inr ()) j h
  · exact Station.wall_face (C:=(M.wrap f).L) (B:=none)
      (m:=some (kind (orderL I) (Border.left i),Border.left i)) (Border.left i) j
      (fun _ => mark_left (orderL I) (orderR I) _ _ M.ψ f.L f.R f.seam _
        ((Border.left_iff _ _).mpr ⟨i,rfl⟩)) h
  exact Station.wall_face (C:=(M.wrap f).R) (B:=some (link _))
    (m:=some (false,Border.right j')) (Border.right j') j
    (fun _ => mark_right (orderR I) M.R.shape M.χ f.seam _
      ((Border.right_iff _ _).mpr (.inr ⟨j',rfl⟩)) (Bay.away_link j')) h

theorem carries (d : M.Room μ) (i : Skin I)
    (h : P ∈ convexHull ℝ (M.parked f '' (net I).corners i)) :
    (M.station f i).carries P := by
  rw [M.placed_corners f d] at h
  rcases i with ((i|j)|i)|⟨p,j⟩
  · exact M.cap_carries f (piece I i) 0 (.inl rfl) h
  · exact Station.wall_face (C:=(M.wrap f).R) (B:=some (link _)) (m:=none)
      (link _) j (fun _ => mark_link) h
  · exact M.cap_carries f (piece I i) 1 (.inr rfl) h
  exact M.rim_carries f p (Casing.orient (select I p).1 j) h

#print axioms carries
end Template
end TriangleTree.Book.Jacket
