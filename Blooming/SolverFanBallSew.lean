import SolverFanBallCut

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

def pairIDs {α : Type} (f : Bool → α) :=
  rowPair (fun b => (false,f b)) (fun b => (true,f b)) false

theorem site_top (t : Tag I) (c : Corner) :
    siteIDs I (Rim.top t) c = (false,faceIDs I t c) := rfl

theorem site_bottom (t : Tag I) (c : Corner) :
    siteIDs I (Rim.bottom t) c = (true,faceIDs I t c) := rfl

theorem site_bridge (j : Fin 2) (c : Corner) :
    siteIDs I (Rim.link j) c = pairIDs (bridgeIDs I) j c := by
  fin_cases j <;> cases c <;> rfl

theorem site_strip (p : Outer I) (j : Fin 2) (c : Corner) :
    siteIDs I (Rim.strip p j) c = pairIDs (rimIDs I p) (orient (select I p).1 j) c :=
  by
    change sew I (rowPair (Rim.mount (select I) (edgeIDs I) p) (Rim.extra p)
      (select I p).1 j c) = _
    cases h : (select I p).1 <;> fin_cases j <;> cases c <;>
      simp [h,rowPair,Rim.name,Rim.mount,Rim.extra,orient,pairIDs,sew,edgeIDs]

#print axioms site_strip
end Casing
end TriangleTree.Book.Jacket
