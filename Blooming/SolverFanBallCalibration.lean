import SolverFanBallProperties
import SolverFanBallSingleton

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

open Deform (Gap)
structure Calibration (a : Tag I → Face) (p : Site I → Point) where
  read : Tag I → Corner → Corner
  full : ∀ i, Function.Bijective (read i)
  before : ∀ i c, Corner.get c (a i) = p (siteIDs I (Rim.top i) (read i c))
  common : ∀ i j c l, Corner.get c (a i) = Corner.get l (a j) →
    siteIDs I (Rim.top i) (read i c) = siteIDs I (Rim.top j) (read j l)

private theorem corner_full (f : Corner → Corner) (h : Function.Surjective f) :
    Function.Bijective f := by
  let _ : Fintype Corner := ⟨{.apex,.lo,.hi},by rintro (_|_|_) <;> simp⟩
  exact (Fintype.bijective_iff_surjective_and_card f).mpr ⟨h,rfl⟩

theorem calibrate {a : Tag I → Face} {p : Site I → Point} {d : ℝ}
    (g : Gap (complex I) p d) (pos : 0 < d)
    (h : ∀ i, vertices (a i) = p '' patches I (Rim.top i)) : Nonempty (Calibration I a p) := by
  have w (i : Tag I) (c : Corner) :
      ∃ l, c.get (a i) = p (siteIDs I (Rim.top i) l) := by
    have t : c.get (a i) ∈ vertices (a i) := by
      cases c
      · exact .inl rfl
      · exact .inr (.inl rfl)
      exact .inr (.inr rfl)
    rw [h] at t
    obtain ⟨_,⟨l,rfl⟩,r⟩ := t
    exact ⟨l,r.symm⟩
  choose f y using w
  have at_top (i : Tag I) : patches I (Rim.top i) ∈ complex I := ⟨_,rfl⟩
  refine ⟨f,fun i => corner_full (f i) ?_,y,?_⟩
  · intro l
    have t : p (siteIDs I (Rim.top i) l) ∈ vertices (a i) := by
      rw [h]
      exact ⟨_,⟨l,rfl⟩,rfl⟩
    obtain ⟨c,e⟩ : ∃ c : Corner, c.get (a i) = p (siteIDs I (Rim.top i) l) := by
      rcases t with v|v|v
      · exact ⟨.apex,v.symm⟩
      · exact ⟨.lo,v.symm⟩
      exact ⟨.hi,v.symm⟩
    exact ⟨c,site_inj I _ (g.vertex pos (at_top i) (at_top i)
      ⟨_,rfl⟩ ⟨_,rfl⟩ ((y i c).symm.trans e))⟩
  intro i j c l e
  exact g.vertex pos (at_top i) (at_top j) ⟨_,rfl⟩ ⟨_,rfl⟩
    ((y i c).symm.trans (e.trans (y j l)))

#print axioms calibrate
end Casing
end TriangleTree.Book.Jacket
