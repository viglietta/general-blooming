import SolverBookHingeLocal
import SolverBookHingeMove
import SolverSampleShellLatch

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

open FanSample.Deck (vertices)
namespace Station
variable {n : ℕ} {U : Station μ} {X P : Point} {z : ℝ} {C : Profile n μ}
    {B : Option (Fin (n+1))}

structure Released (U : Station μ) (z : ℝ) (P : Point) : Prop where
  layer : z ∈ UnitRange
  level : Height P z (thickness μ)
  issued : ∃ X, U.contains X ∧ P = trace U.M.K (thickness μ) X U.tag 0

theorem Released.limit (r : U.Released z P) {h : Fin (U.n+1)} {b : Bool} {φ : ℝ}
    (s : Aperture μ φ) (w : (U.M.K h).shift = -sign b * offset μ φ)
    (p : compatible U.M.K μ h b U.tag) :
    0 ≤ gate (U.M.K h) (thickness μ) P := by
  obtain ⟨X,x,rfl⟩ := r.issued
  exact le_trans (mul_nonneg (mul_nonneg (Part.residual_pos x s).le (Part.nonneg x))
    (by norm_num)) (Part.gate x U.M.F s w p ⟨le_rfl,zero_le_one⟩)

def released (U : Station μ) (X : Point) :=
  trace U.M.K (thickness μ) (U.pull X) U.tag 0

theorem cap_depth {ι : Type} (D : Fill.Mesh ι n) (j : ι) (h : z ∈ UnitRange)
    (a : X ∈ convexHull ℝ (vertices (Block.tile C D z j))) :
    Height ((Station.mk _ C B none).released X) z (thickness μ) := by
  have b : X ∈ Block.physical C '' Block.cap C z := by
    rw [Block.cap_image C D h]
    exact mem_iUnion.mpr ⟨j,a⟩
  obtain ⟨P,x,rfl⟩ := b
  let W := Station.mk _ C B none
  change Height (placed (thickness μ) (W.pull (W.base P))) z (thickness μ)
  rw [W.pull_base]
  exact congrArg (· * thickness μ) x.2

theorem board_depth (F : Casing I μ) (i : Piece I) (h : z ∈ UnitRange)
    (a : X ∈ convexHull ℝ (vertices (F.byPiece z i))) :
    Height ((Bay.station F (Bay.cover i)).released X) z (thickness μ) := by
  rcases i with (x|y)|(i|j)
  · exact cap_depth (C:=F.rows x.1) (B:=none) (Fill.rays (n:=rowTurns x.1+2) (by omega)) x.2 h a
  · exact cap_depth (C:=F.cols y.1) (B:=none) (Fill.rays (n:=colTurns y.1+2) (by omega)) y.2 h a
  · exact cap_depth (C:=F.L) (B:=none) (Fill.hubs .left (Casing.left_size I)) i h a
  exact cap_depth (C:=F.R) (B:=some (link _)) (Fill.hubs .right (right_size I)) j h a

theorem strip_depth {b : Bool} {j : Fin (U.n+1)} (u : U.tag = some (b,j)) (X : Point) :
    Height (U.released X) (endVal b) (thickness μ) := by
  unfold Height released
  rw [u]
  cases b <;> simp [trace,swing,cross,SaddleShell.pose,endVal]

theorem outer_depth (F : Casing I μ) (p : Outer I) (X : Point) :
    Height ((Bay.station F (Bay.outer p)).released X) (endVal (select I p).1) (thickness μ) := by
  let U := Bay.station F (Bay.outer p)
  have w : ∃ j, U.tag = some ((select I p).1,j) := by
    dsimp only [U]
    rcases p with ((i|k)|(i|k))|(i|k)
    · exact ⟨Bay.hook (.inl i.2),rfl⟩
    · exact ⟨Bay.hook (.inl k.2),rfl⟩
    · exact ⟨Fin.last _,rfl⟩
    · exact ⟨Fin.last _,rfl⟩
    · rw [← Bay.left_kind]
      exact ⟨Border.left i,rfl⟩
    exact ⟨Border.right k,rfl⟩
  obtain ⟨_,h⟩ := w
  exact strip_depth (U:=U) h X

#print axioms outer_depth
end Station

namespace Template.Track
variable (M : Template I) (f : M.Fits μ) (D : Track I) (d : M.Room μ)
    {X : Point}

include d in
theorem landing (i : Skin I)
    (h : X ∈ convexHull ℝ (M.parked f '' (net I).corners i)) :
    ∃ z, (M.station f i).Released z ((M.station f i).released X) ∧
      (D.after M f i).f X = (D.pose M f z (Bay.ofFace i)).f ((M.station f i).released X) := by
  have u := M.carries f d i h
  have w := D.read_at M f i u
  rw [M.placed_corners f d] at h
  rcases i with ((i|j)|i)|⟨p,j⟩
  · exact ⟨0,⟨⟨le_rfl,zero_le_one⟩,Station.board_depth (M.wrap f) (piece I i)
      ⟨le_rfl,zero_le_one⟩ h,_,u,rfl⟩,w⟩
  · let U := M.station f (Rim.link j)
    have c : Part U.M.K U.B μ (U.pull X) U.tag := u
    exact ⟨(U.pull X).2.2,⟨c.cell.1,rfl,_,u,rfl⟩,w⟩
  · exact ⟨1,⟨⟨zero_le_one,le_rfl⟩,Station.board_depth (M.wrap f) (piece I i)
      ⟨zero_le_one,le_rfl⟩ h,_,u,rfl⟩,w⟩
  have l : endVal (select I p).1 ∈ UnitRange := by cases (select I p).1 <;> simp [endVal,UnitRange]
  exact ⟨_,⟨l,Station.outer_depth (M.wrap f) p X,_,u,rfl⟩,w⟩

#print axioms landing
end Template.Track
end TriangleTree.Book.Jacket
