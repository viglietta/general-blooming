import SolverSampleShellBay
import SolverSampleShellPull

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

namespace Template
open Casing
variable (M : Template I) (f : M.Fits μ)

def station (i : Skin I) := Bay.station (M.wrap f) (Bay.ofFace i)
def travel (i : Skin I) := (M.station f i).move
def parked (x : Cut I) := (M.wrap f).position (sew I x)

def letgo (u : ℝ) : Cut I → Point
  | .inl x => (M.wrap f).position x
  | .inr (p,b) => (M.travel f (Rim.strip p 0) u).f (M.parked f (.inr (p,b)))

theorem pair (p : Outer I) (j : Fin 2) :
    M.travel f (Rim.strip p j) = M.travel f (Rim.strip p 0) := rfl

theorem rest (t : Piece I) (u : ℝ) (P : Point) :
    ((Bay.station (M.wrap f) (Bay.cover t)).move u).f P = P := by
  rcases t with (i|j)|(l|r) <;> rfl

theorem hold (i : Rim.Core (Tag I)) (u : ℝ) (P : Point) :
    (M.travel f (.inl i) u).f P = P := by
  rcases i with (i|j)|i
  · exact M.rest f _ u P
  · rfl
  exact M.rest f _ u P

theorem physical (d : M.Room μ) (i : Skin I) (c : Corner) :
    M.parked f (cutIDs I i c) = c.get ((M.wrap f).surface i) :=
  (M.wrap f).read_surface (M.closure f (M.apart f d)) i c

theorem placed_corners (d : M.Room μ) (i : Skin I) :
    M.parked f '' (net I).corners i = vertices ((M.wrap f).surface i) := by
  rw [Cover.actual,← Set.range_comp]
  ext x
  constructor
  · rintro ⟨c,rfl⟩
    rw [Function.comp_apply,M.physical f d]
    cases c
    · exact .inl rfl
    · exact .inr (.inl rfl)
    exact .inr (.inr rfl)
  rintro (rfl|rfl|rfl)
  · exact ⟨.apex,M.physical f d _ _⟩
  · exact ⟨.lo,M.physical f d _ _⟩
  exact ⟨.hi,M.physical f d _ _⟩

#print axioms pair
#print axioms hold
#print axioms placed_corners
end Template
end TriangleTree.Book.Jacket
