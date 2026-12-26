import SolverBookDriven
import SolverBookShortened
import SolverWingAxisFeed
import SolverSampleClipSides

noncomputable section
namespace TriangleTree.Book.Clear
open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open SaddleKin (V coords)
open Comparisons Comparisons.Wing Attach Crossing
open TriangleTree.Blade.Joint (Entry Corner Segment Bound)
open scoped Classical
set_option maxHeartbeats 150000
set_option synthInstance.maxSize 512

variable {n : ℕ} {I : SingleCut.Instance n} {r : ℝ}
    (S : Space r (Fintype.card (A I))) (T : Space r (Fintype.card (B I)))
    {ι : Type} {f g : ι → Face} {E G : Entry f}

open FanSample
open FanSample.Deck (vertices base Pt)
open FanSample.Clip (Interval)
variable {S T} {θ δ : ℝ}

theorem corner_of_vertex {p : Pt} {f : Face} (h : p ∈ vertices f) :
    ∃ c : Corner, c.get f = p := by
  rcases h with e|e|e
  · exact ⟨.apex,e.symm⟩
  · exact ⟨.lo,e.symm⟩
  exact ⟨.hi,(Set.mem_singleton_iff.mp e).symm⟩

theorem rowClipped (w : |δ| ≤ 3) (i : A I) (s : Interval)
    (e : Driven S T θ (.inl none) g E)
    (a : Driven S T θ (.inl (some i)) g G)
    (h : G.model = (rowTrim S T w i s).chain.face 0)
    (u : base (rowTrim S T w i s) ⊆ vertices E.model) :
    Bound g E G (rowAxis S i) (rowOrigin S i)
      (Spin.dial (rowAxis S i) (r^27/2) (FreeNet.readL (home I) i)) := by
  obtain ⟨x,y,n,l,r⟩ := Crossing.Strip.row_axis S i
  exact rowPressed i e a (shortened (rowChart S T w i) s (rowCycle S T w i)
    n l r h (corner_of_vertex (u (.inl rfl))) (corner_of_vertex (u (.inr rfl))))

theorem colClipped (w : |δ| ≤ 3) (i : B I) (s : Interval)
    (e : Driven S T θ (.inr none) g E)
    (a : Driven S T θ (.inr (some i)) g G)
    (h : G.model = (colTrim S T w i s).chain.face 0)
    (u : base (colTrim S T w i s) ⊆ vertices E.model) :
    Bound g E G (colAxis T i) (colOrigin T i)
      (Spin.dial (colAxis T i) (r^27/2) (FreeNet.readR (home I) i)) := by
  obtain ⟨x,y,n,l,r⟩ := Crossing.Strip.col_axis T i
  exact colPressed i e a (shortened (colChart S T w i) s (colCycle S T w i)
    n.symm r l h (corner_of_vertex (u (.inl rfl))) (corner_of_vertex (u (.inr rfl))))

#print axioms rowClipped
#print axioms colClipped
end TriangleTree.Book.Clear
