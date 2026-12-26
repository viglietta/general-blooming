import SolverFanGapContact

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

open TriangleTree.Blade.Joint (Corner)
namespace Casing
variable {k : ℕ} {I : SingleCut.Instance k} {μ z : ℝ} (C : Casing I μ)

open Quilt (Local Share)
variable {y : Point} {R U : Set (Site I)}

def HubL := Local C.L (leftID I) (Fill.hubs .left (left_size I)) C.left.layout.free
def HubR := Local C.R (rightID I) (Fill.hubs .right (right_size I)) C.right.layout.free
def WingL (i : A I) := Local (C.rows i) (rowID I i)
    (Fill.rays (n:=rowTurns i+2) (by omega)) (fun j => j ≠ 0)
def WingR (j : B I) := Local (C.cols j) (colID I j)
    (Fill.rays (n:=colTurns j+2) (by omega)) (fun i => i ≠ 0)

def OnL (y : Point) (R : Set (Site I)) := C.HubL y R ∨ ∃ i, C.WingL i y R
def OnR (y : Point) (R : Set (Site I)) := C.HubR y R ∨ ∃ j, C.WingR j y R
def Located (y : Point) (R : Set (Site I)) := C.OnL y R ∨ C.OnR y R

theorem left_pair (a : C.Closed) (i : A I) (p : C.HubL y R) (q : C.WingL i y U) :
    Share R U :=
  Quilt.Local.on_seam p q false (C.left.edge_closed i) (qj:=0) (fun h => h rfl)
    (a.rows.meet i ⟨Quilt.Local.belongs p,Quilt.Local.belongs q⟩)
    (C.row_seam i) (a.rows.join i)

theorem right_pair (a : C.Closed) (j : B I) (p : C.HubR y R) (q : C.WingR j y U) :
    Share R U :=
  Quilt.Local.on_seam p q true (C.right.edge_closed j) (qj:=0) (fun h => h rfl)
    (a.cols.meet j ⟨Quilt.Local.belongs p,Quilt.Local.belongs q⟩)
    (C.col_seam j) (a.cols.join j)

theorem localL (a : C.Closed) (p : C.OnL y R) (q : C.OnL y U) : Share R U := by
  rcases p with p|⟨i,p⟩ <;> rcases q with q|⟨j,q⟩
  · exact Quilt.Local.internal (Fill.hubs_good .left (left_size I)) p q
  · exact C.left_pair a j p q
  · exact (C.left_pair a i q p).symm
  by_cases e : i = j
  · subst j
    exact Quilt.Local.internal (Fill.rays_good (n:=rowTurns i+2) (by omega)) p q
  exact (Set.disjoint_left.mp (a.rows.apart i j e)
    (Quilt.Local.belongs p) (Quilt.Local.belongs q)).elim

theorem localR (a : C.Closed) (p : C.OnR y R) (q : C.OnR y U) : Share R U := by
  rcases p with p|⟨i,p⟩ <;> rcases q with q|⟨j,q⟩
  · exact Quilt.Local.internal (Fill.hubs_good .right (right_size I)) p q
  · exact C.right_pair a j p q
  · exact (C.right_pair a i q p).symm
  by_cases e : i = j
  · subst j
    exact Quilt.Local.internal (Fill.rays_good (n:=colTurns i+2) (by omega)) p q
  exact (Set.disjoint_left.mp (a.cols.apart i j e)
    (Quilt.Local.belongs p) (Quilt.Local.belongs q)).elim

theorem spine_pair (a : C.Closed) (p : C.OnL y R) (q : C.OnR y U) : Share R U := by
  have l : y ∈ C.left.solid := by
    rcases p with k|⟨i,k⟩
    · exact .inl (Quilt.Local.belongs k)
    exact .inr (mem_iUnion.mpr ⟨i,Quilt.Local.belongs k⟩)
  have r : y ∈ C.right.solid := by
    rcases q with k|⟨j,k⟩
    · exact .inl (Quilt.Local.belongs k)
    exact .inr (mem_iUnion.mpr ⟨j,Quilt.Local.belongs k⟩)
  have e := a.contact ⟨l,r⟩
  have d : y ∈ Block.wall C.R C.right.base := by
    obtain ⟨u,h,z,b,k⟩ := e
    exact ⟨1-u,interval true h,z,b,k.trans (a.seam u z h b)⟩
  have h : C.HubL y R := Or.resolve_right p (by
    rintro ⟨i,v⟩
    exact Set.disjoint_left.mp (C.left.avoids a.rows i) e (Quilt.Local.belongs v))
  have k : C.HubR y U := Or.resolve_right q (by
    rintro ⟨j,v⟩
    exact Set.disjoint_left.mp (C.right.avoids a.cols j) d (Quilt.Local.belongs v))
  exact Quilt.Local.on_seam h k true C.left.base_closed C.right.base_closed e
    C.spine_seam a.seam

theorem common_site (a : C.Closed) (p : C.Located y R) (q : C.Located y U) : Share R U := by
  rcases p with p|p <;> rcases q with q|q
  · exact C.localL a p q
  · exact C.spine_pair a p q
  · exact (C.spine_pair a q p).symm
  exact C.localR a p q

#print axioms common_site
end Casing
end TriangleTree.Book.Jacket
