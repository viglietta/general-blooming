import SolverFanGapTwo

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

variable {n : ℕ} {ι : Type} {M : Profile n μ} {f : Fin (n+1) → Identifier I}
    {D : Fill.Mesh ι n} {g : Fin (n+1) → Prop}
    {N : Corner → Site I}

def OnBlock (M : Profile n μ) (f : Fin (n+1) → Identifier I)
    (D : Fill.Mesh ι n) (g : Fin (n+1) → Prop) :=
  (∀ z ∈ UnitRange, ∀ i, C.vertex z (f i) = Block.mark M i 0 z) ∧
  Function.Injective f ∧
  (∀ y R, Local M f D g y R → C.Located y R)

def records (N : Corner → Site I) := ∀ y R, Quilt.Packet C.position y R →
  R ⊆ range N → C.Located y R

theorem record (a : C.OnBlock M f D g) (m : Corner → Quilt.Pin n)
    (h : Quilt.lies D g (range m)) (e : ∀ c, N c = Quilt.tag f (m c)) :
    C.records N := by
  intro y R p r
  apply a.2.2 y R
  have z (w) : C.position (Quilt.tag f w) = Block.physical M (Quilt.point M w) :=
    a.1 _ (Quilt.between w.1) w.2
  apply Quilt.localize p a.2.1 z h
  intro i k
  obtain ⟨c,rfl⟩ := r k
  exact ⟨_,⟨c,rfl⟩,(e c).symm⟩

theorem record_cap (a : C.OnBlock M f D g) (b : Bool) (i : ι) :
    C.records (fun c => (b,f (node D i c))) :=
  C.record a (fun c => (b,node D i c)) (.inl ⟨b,i,Subset.rfl⟩) (fun _ => rfl)

theorem record_wall (a : C.OnBlock M f D g) (i : Fin (n+1)) (u : g i) (j : Fin 2) :
    C.records (pairIDs (f ∘ endpoint i) j) := by
  apply C.record a (pairIDs (endpoint i) j) (.inr ⟨i,u,j,Subset.rfl⟩)
  intro c
  fin_cases j <;> cases c <;> rfl

theorem namesL : C.OnBlock C.L (leftID I) (Fill.hubs .left (left_size I)) C.left.layout.free :=
  ⟨fun _ _ => C.vertex_left,leftID_inj I,fun _ _ h => .inl (.inl h)⟩

theorem namesR (a : C.Closed) :
    C.OnBlock C.R (rightID I) (Fill.hubs .right (right_size I)) C.right.layout.free :=
  ⟨fun _ h => C.vertex_right a h,rightID_inj I,fun _ _ h => .inr (.inl h)⟩

theorem namesRow (a : C.Closed) (i : A I) : C.OnBlock (C.rows i) (rowID I i)
    (Fill.rays (n:=rowTurns i+2) (by omega)) (fun j => j ≠ 0) :=
  ⟨fun _ h => C.vertex_row a h i,rowID_inj I i,fun _ _ h => .inl (.inr ⟨i,h⟩)⟩

theorem namesCol (a : C.Closed) (j : B I) : C.OnBlock (C.cols j) (colID I j)
    (Fill.rays (n:=colTurns j+2) (by omega)) (fun i => i ≠ 0) :=
  ⟨fun _ h => C.vertex_col a h j,colID_inj I j,fun _ _ h => .inr (.inr ⟨j,h⟩)⟩

#print axioms record
end Casing
end TriangleTree.Book.Jacket
