import SolverBookHingeMarks
import SolverBookHingeMove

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

open Growth Growth.Cover Output Set
open TriangleTree.Blade.Joint (Corner)
open Joint (endVal)
set_option synthInstance.maxHeartbeats 100000

open Casing
open TriangleTree.Blade (source source_cancel)
namespace Template.Track
variable (M : Template I) (f : M.Fits μ) (D : Track I)

def shift (z : ℝ) (p : Bay I) (P : Point) :=
  (D.pose M f z p).f (source (Bay.station (M.wrap f) p).M.E P)

theorem shift_strip (z : ℝ) (p : Outer I) (P : Point) :
    D.shift M f z (Bay.outer p) P = D.shift M f z (Bay.cover (piece I (select I p).2)) P := by
  change _ = D.shift M f z (Bay.cover (piece I (tag I (part I p).2))) P
  rw [show piece I (tag I (part I p).2) = (part I p).2 from (numbering I).right_inv _]
  rcases p with ((j|j)|(i|i))|(i|i) <;> rfl

theorem change_frame {n : ℕ} {ι : Type} (C : Profile n μ) (E : Placement)
    (z : ℝ) (t : Fill.Mesh ι n) (i : ι) (c : Corner) :
    E.f (source C.E (c.get (Block.tile C t z i))) =
      c.get (Block.tile {C with E := E} t z i) := by
  rw [atNode,atNode]
  unfold Block.mark Block.physical
  rw [source_cancel]

theorem caps (z : ℝ) (i : Piece I) (c : Corner) :
    D.shift M f z (Bay.cover i) (c.get ((M.wrap f).byPiece z i)) =
      c.get ((D.panel M f z).byPiece z i) := by
  rcases i with (x|y)|(i|j)
  · exact change_frame ((M.wrap f).rows x.1) (D.row M f z x.1)
      z (Fill.rays (n:=rowTurns x.1+2) (by omega)) x.2 c
  · exact change_frame ((M.wrap f).cols y.1) (D.col M f z y.1)
      z (Fill.rays (n:=colTurns y.1+2) (by omega)) y.2 c
  · exact change_frame (M.wrap f).L (D.west M f z) z (Fill.hubs .left (left_size I)) i c
  exact change_frame (M.wrap f).R M.R.E z (Fill.hubs .right (right_size I)) j c

def ground (x : Site I) := (D.panel M f (depth x.1)).position x

theorem moves (d : M.Room μ) (e : M.Bonded f D) (i : Tag I)
    (b : Bool) (x : Identifier I) (h : x ∈ ids I i) :
    D.shift M f (depth b) (Bay.cover (piece I i)) ((M.wrap f).position (b,x)) =
      D.ground M f (b,x) := by
  obtain ⟨c,rfl⟩ := h
  have g : depth b ∈ UnitRange := by cases b <;> simp [depth,UnitRange]
  change D.shift M f _ _ ((M.wrap f).vertex (depth b) (pieceIDs I (piece I i) c)) =
    (D.panel M f (depth b)).vertex (depth b) (pieceIDs I (piece I i) c)
  rw [Casing.read_piece _ (M.closure f (M.apart f d)) g,D.caps,
      (D.joined M f _ e).at_piece g]

theorem stays (d : M.Room μ) (e : M.Bonded f D)
    (b : Bool) (x : RightIndex I) :
    (M.wrap f).position (b,rightID I x) = D.ground M f (b,rightID I x) := by
  have g : depth b ∈ UnitRange := by cases b <;> simp [depth,UnitRange]
  change (M.wrap f).vertex (depth b) (rightID I x) =
    (D.panel M f (depth b)).vertex (depth b) (rightID I x)
  rw [Casing.vertex_right _ (M.closure f (M.apart f d)) g,
      (D.joined M f _ e).right_at g]
  rfl

def location : Casing.Cut I → Point
  | .inl x => D.ground M f x
  | .inr (p,b) => (D.after M f (Rim.strip p 0)).f (M.parked f (.inr (p,b)))

theorem bridge (d : M.Room μ) (e : M.Bonded f D)
    (j : Fin 2) (c : Corner) :
    let i : Skin I := .inl (.inl (.inr j))
    let x := cutIDs I i c
    (D.after M f i).f (M.parked f x) = D.location M f x := by
  have z (b p : Bool) :
      (D.after M f (.inl (.inl (.inr j)))).f
        (M.parked f (Rim.name b (bridgeIDs I p))) =
      D.location M f (Rim.name b (bridgeIDs I p)) :=
    (TriangleTree.Blade.source_spec M.R.E _).trans
      (D.stays M f d e b (endpoint (Border.bridge _) p))
  rcases (by decide : ∀ j : Fin 2, j = 0 ∨ j = 1) j with rfl|rfl
  · cases c
    · exact z false false
    · exact z false true
    exact z true true
  cases c
  · exact z false false
  · exact z true true
  exact z true false

#print axioms moves
#print axioms bridge
end Template.Track
end TriangleTree.Book.Jacket
