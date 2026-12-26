import SolverFanBallSelected
import IntegerTriangleNet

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
variable {k : ℕ} {I : SingleCut.Instance k}

open Deform (Gap Selected)
open TriangleTree.Blade.Joint (starts)
variable {a b : Tag I → Face} {p q : Site I → Point}
    {f g : Skin I → Face}
namespace Calibration
variable (H : Calibration I a p)

open Repaired

theorem top_eq (I : SingleCut.Instance k) (i : Tag I) :
    sewn I (Rim.top i) = siteIDs I (Rim.top i) :=
  same_cover I _

theorem top_cut (I : SingleCut.Instance k) (i : Tag I) :
    labels I (Rim.top i) = cutIDs I (Rim.top i) :=
  covers I _

theorem sewnSamples (g : Skin I → Face) (u : ∀ i c, Corner.get c (f i) = q (sewn I i c))
    (i : Skin I) : starts (Output.data f g) i = q '' range (sewn I i) := by
  ext x
  constructor
  · rintro ⟨v,h,rfl⟩
    change v ∈ Output.data f g i at h
    simp [Output.data,Output.row] at h
    rcases h with rfl|rfl|rfl
    · exact ⟨_,⟨.apex,rfl⟩,(u i .apex).symm⟩
    · exact ⟨_,⟨.lo,rfl⟩,(u i .lo).symm⟩
    exact ⟨_,⟨.hi,rfl⟩,(u i .hi).symm⟩
  rintro ⟨_,⟨c,rfl⟩,rfl⟩
  exact ⟨_,written f g i c,u i c⟩

def selectRepaired (b : Tag I → Face)
    (u : ∀ i c, Corner.get c (f i) = q (sewn I i c))
    (unq : ∀ (i : Tag I) (w : Skin I), range (sewn I (Rim.top i)) ⊆ range (sewn I w) → w = Rim.top i)
    (v : ∀ i j c l, labels I i c = labels I j l → c.get (g i) = l.get (g j)) :
    Selected (Repaired.complex I) p q a b (H.copy f) (H.copy g) (Output.data f g) Rim.top where
  L := fun w => range (sewn I w)
  N := H.address
  included i := ⟨i,rfl⟩
  samples := sewnSamples g u
  labels := fun _ _ e => Sum.inl.inj (Sum.inl.inj (Sum.inl.inj e))
  each i := by rw [top_eq]; exact H.identifies i
  proper i := (site_inj I (Rim.top i)).comp (H.full i).1
  unique i w e := unq i w e
  before := H.before
  given i c := by rw [H.get,u,top_eq]; rfl
  present i c := by rw [H.get,H.get]; exact written _ _ _ _
  retained i j c l e _ := by
    have k := H.common i j c l e
    refine ⟨k,?_⟩
    rw [H.get,H.get]
    apply v
    rw [top_cut,top_cut]
    exact (congrArg (@Sum.inl (Site I) (Outer I × Bool)) k)

#print axioms selectRepaired
end Calibration
end Casing
end TriangleTree.Book.Jacket
