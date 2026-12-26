import SolverFanBallEdgeIDs
import SolverFanBallSurfaceTags
import SolverTreeCut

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
variable {k : ℕ} (I : SingleCut.Instance k)

abbrev Cut := Rim.Label (Identifier I) (Outer I)
abbrev Site := Bool × Identifier I

def rowPair {α : Type} (u v : Bool → α) (b : Bool) (j : Fin 2) : Corner → α :=
  if b then
    if j = 0 then fun c => match c with
      | .apex => v true
      | .lo => u false
      | .hi => u true
    else fun c => match c with
      | .apex => v true
      | .lo => v false
      | .hi => u false
  else
    if j = 0 then fun c => match c with
      | .apex => u false
      | .lo => u true
      | .hi => v true
    else fun c => match c with
      | .apex => u false
      | .lo => v true
      | .hi => v false

theorem pair_range {α : Type} (u v : Bool → α) (b : Bool) (j : Fin 2) :
    range (rowPair u v b j) = Rim.pair u v j := by
  rcases (by decide : ∀ j : Fin 2, j = 0 ∨ j = 1) j with rfl|rfl <;> cases b
  all_goals
    ext x
    rw [mem_range]
    constructor
    · rintro ⟨(_|_|_),rfl⟩ <;> simp [rowPair,Rim.pair]
    rintro (rfl|rfl|rfl) <;> first | exact ⟨.apex,rfl⟩ | exact ⟨.lo,rfl⟩ | exact ⟨.hi,rfl⟩

def cutIDs : Skin I → Corner → Cut I
  | .inl (.inl (.inl t)) => Rim.name false ∘ faceIDs I t
  | .inl (.inl (.inr j)) =>
    rowPair (Rim.name false ∘ bridgeIDs I) (Rim.name true ∘ bridgeIDs I) false j
  | .inl (.inr t) => Rim.name true ∘ faceIDs I t
  | .inr ⟨p,j⟩ =>
    rowPair (Rim.mount (select I) (edgeIDs I) p) (Rim.extra p) (select I p).1 j

theorem cut_range (t : Skin I) :
    range (cutIDs I t) = Rim.mesh (select I) (fun i => range (faceIDs I i))
      (edgeIDs I) (bridgeIDs I) t := by
  rcases t with ((i|j)|i)|⟨p,j⟩
  · exact range_comp (Rim.name (κ:=Outer I) false) (faceIDs I i)
  · exact pair_range _ _ _ _
  · exact range_comp (Rim.name (κ:=Outer I) true) (faceIDs I i)
  exact pair_range _ _ _ _

def sew : Cut I → Site I
  | .inl x => x
  | .inr (p,b) => (!(select I p).1,edgeIDs I p b)

def siteIDs (t : Skin I) : Corner → Site I := sew I ∘ cutIDs I t

#print axioms cut_range
end Casing
end TriangleTree.Book.Jacket
