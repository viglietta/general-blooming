import SolverFanBallRead
import SolverFanBallSew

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

def depth (b : Bool) : ℝ := if b then 1 else 0
def position (x : Site I) := C.vertex (depth x.1) x.2

theorem read_pair {n : ℕ} (M : Profile n μ) (f : Fin (n+1) → Identifier I)
    (e : ∀ z ∈ UnitRange, ∀ j, C.vertex z (f j) = Block.mark M j 0 z)
    (i : Fin (n+1)) (j : Fin 2) (c : Corner) :
    C.position (pairIDs (f ∘ endpoint i) j c) = c.get (Block.strip M i j) := by
  have a : (0:ℝ) ∈ UnitRange := ⟨le_rfl,zero_le_one⟩
  have b : (1:ℝ) ∈ UnitRange := ⟨zero_le_one,le_rfl⟩
  rcases (by decide : ∀ j : Fin 2, j = 0 ∨ j = 1) j with rfl|rfl
  · cases c
    · exact e 0 a i
    · exact (e 0 a (i+1)).trans (next_mark M i a)
    exact (e 1 b (i+1)).trans (next_mark M i b)
  cases c
  · exact e 0 a i
  · exact (e 1 b (i+1)).trans (next_mark M i b)
  exact e 1 b i

theorem read_link (a : C.Closed) (j : Fin 2) (c : Corner) :
    C.position (pairIDs (bridgeIDs I) j c) = c.get (C.link j) :=
  C.read_pair C.R (rightID I) (fun _ h => C.vertex_right a h)
    (Border.bridge _) j c

theorem read_rim (a : C.Closed) (p : Outer I) (j : Fin 2) (c : Corner) :
    C.position (pairIDs (rimIDs I p) j c) = c.get (C.rim p j) := by
  rcases p with ((i|l)|(i|l))|(x|y)
  · exact C.read_pair (C.rows i.1) (rowID I i.1) (fun _ h => C.vertex_row a h i.1)
      (Border.turn i.2) j c
  · exact C.read_pair (C.cols l.1) (colID I l.1) (fun _ h => C.vertex_col a h l.1)
      (Border.turn l.2) j c
  · exact C.read_pair (C.rows i) (rowID I i) (fun _ h => C.vertex_row a h i)
      (Fin.last _) j c
  · exact C.read_pair (C.cols l) (colID I l) (fun _ h => C.vertex_col a h l)
      (Fin.last _) j c
  · exact C.read_pair C.L (leftID I) (fun _ _ => C.vertex_left) (Border.left x) j c
  exact C.read_pair C.R (rightID I) (fun _ h => C.vertex_right a h) (Border.right y) j c

theorem read_surface (a : C.Closed) (t : Skin I) (c : Corner) :
    C.position (siteIDs I t c) = c.get (C.surface t) := by
  rcases t with ((i|j)|i)|⟨p,j⟩
  · exact C.read_board a (z:=0) ⟨le_rfl,zero_le_one⟩ i c
  · rw [show siteIDs I (.inl (.inl (.inr j))) c = _ from site_bridge I j c]
    exact C.read_link a j c
  · exact C.read_board a (z:=1) ⟨zero_le_one,le_rfl⟩ i c
  rw [show siteIDs I (.inr ⟨p,j⟩) c = _ from site_strip I p j c]
  exact C.read_rim a p _ c

#print axioms read_surface
end Casing
end TriangleTree.Book.Jacket
