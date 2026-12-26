import SolverFanBallCase
import SolverFanBallStrip

noncomputable section
namespace TriangleTree.Book.Jacket
open SaddleShell Set
open scoped Classical
set_option maxHeartbeats 340000
set_option maxRecDepth 4096

open Growth Growth.Cover Output
open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open Comparisons Comparisons.Wing FanSample
open FanSample.Deck (vertices)
open Clear.Order.Layout (Tile)
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 100000

namespace Casing
variable {k : ℕ} {I : SingleCut.Instance k} {μ : ℝ} (C : Casing I μ)

def rim : Outer I → Fin 2 → Face
  | .inl (.inl (.inl i)) => Block.strip (C.rows i.1) (Border.turn i.2)
  | .inl (.inl (.inr j)) => Block.strip (C.cols j.1) (Border.turn j.2)
  | .inl (.inr (.inl i)) => Block.strip (C.rows i) (Fin.last _)
  | .inl (.inr (.inr j)) => Block.strip (C.cols j) (Fin.last _)
  | .inr (.inl i) => Block.strip C.L (Border.left i)
  | .inr (.inr j) => Block.strip C.R (Border.right j)

def link : Fin 2 → Face := Block.strip C.R (Border.bridge _)

def orient (b : Bool) (j : Fin 2) : Fin 2 := if b then 1-j else j

theorem twice (b : Bool) (j : Fin 2) : orient b (orient b j) = j := by
  cases b <;> fin_cases j <;> decide

def surface : Skin I → Face
  | .inl (.inl (.inl t)) => C.board 0 t
  | .inl (.inl (.inr j)) => C.link j
  | .inl (.inr t) => C.board 1 t
  | .inr ⟨p,j⟩ => C.rim p (orient (select I p).1 j)

theorem top (i : Tag I) : C.surface (Rim.top i) = C.board 0 i := rfl
theorem bottom (i : Tag I) : C.surface (Rim.bottom i) = C.board 1 i := rfl
theorem bridge (j : Fin 2) : C.surface (Rim.link j) = C.link j := rfl
theorem strip (p : Outer I) (j : Fin 2) :
    C.surface (Rim.strip p j) = C.rim p (orient (select I p).1 j) := rfl

theorem rims (p : Outer I) :
    Fill.union (C.rim p) ⊆ Fill.union C.surface := by
  apply iUnion_subset
  intro j
  have e := C.strip p (orient (select I p).1 j)
  rw [twice] at e
  rw [← e]
  exact subset_iUnion (fun t => convexHull ℝ (vertices (C.surface t))) _

theorem links : Fill.union C.link ⊆ Fill.union C.surface := by
  apply iUnion_subset
  intro j
  rw [← C.bridge]
  exact subset_iUnion (fun t => convexHull ℝ (vertices (C.surface t))) _

theorem either (z : ℝ) (p : z = 0 ∨ z = 1) (i : Piece I) :
    convexHull ℝ (vertices (C.byPiece z i)) ⊆ Fill.union C.surface := by
  rw [← C.board_tag]
  rcases p with rfl|rfl
  · rw [← C.top]
    exact subset_iUnion (fun t => convexHull ℝ (vertices (C.surface t))) _
  rw [← C.bottom]
  exact subset_iUnion (fun t => convexHull ℝ (vertices (C.surface t))) _

#print axioms rims
#print axioms either
end Casing
end TriangleTree.Book.Jacket
