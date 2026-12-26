import SolverFanBallProperties
import SolverBookReaderWriter
import SolverFanMeshGeneral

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

open Development
open Deform (General Marks)

def initial (q : Site I → Point) (t : Skin I) : Face :=
  ⟨q (siteIDs I t .apex),q (siteIDs I t .lo),q (siteIDs I t .hi)⟩

theorem initial_read (q : Site I → Point) (i : Skin I) (c : Corner) :
    c.get (initial I q i) = q (siteIDs I i c) := by cases c <;> rfl

theorem rows_of_general {q : Site I → Point} (M : Marks (Site I)) (h : General q) :
    Reader.Rows (Address.chart I) (q ∘ sew I) (initial I q) where
  reads := initial_read I q
  proper t := h.proper M (i:=siteIDs I t .hi) (j:=siteIDs I t .lo) (k:=siteIDs I t .apex)
    ((site_inj I t).ne (by intro e; cases e))
    ((site_inj I t).ne (by intro e; cases e))
    ((site_inj I t).ne (by intro e; cases e))

#print axioms rows_of_general
end Casing
end TriangleTree.Book.Jacket
