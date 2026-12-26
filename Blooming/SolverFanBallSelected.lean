import SolverFanBallCalibration
import SolverFanBallTop
import SolverFanMeshSelected
import SolverBookOutputWriter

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

def address (i : Tag I) (c : Corner) := siteIDs I (Rim.top i) (H.read i c)
def copy (f : Skin I → Face) (i : Tag I) : Face :=
  ⟨(H.read i .apex).get (f (Rim.top i)),(H.read i .lo).get (f (Rim.top i)),
    (H.read i .hi).get (f (Rim.top i))⟩

theorem get (f : Skin I → Face) (i : Tag I) (c : Corner) :
    c.get (H.copy f i) = (H.read i c).get (f (Rim.top i)) := by cases c <;> rfl

theorem identifies (i : Tag I) :
    patches I (Rim.top i) = {H.address i .apex,H.address i .lo,H.address i .hi} := by
  ext x
  constructor
  · rintro ⟨d,rfl⟩
    obtain ⟨(_|_|_),rfl⟩ := (H.full i).2 d
    · exact .inl rfl
    · exact .inr (.inl rfl)
    exact .inr (.inr rfl)
  rintro (rfl|rfl|rfl)
  · exact ⟨H.read i .apex,rfl⟩
  · exact ⟨H.read i .lo,rfl⟩
  exact ⟨H.read i .hi,rfl⟩

theorem written (f g : Skin I → Face) (i : Skin I) (c : Corner) :
    (c.get (f i),c.get (g i)) ∈ Output.data f g i := by
  cases c <;> simp [Output.data,Output.row,Corner.get]

theorem samples (g : Skin I → Face) (u : ∀ i c, Corner.get c (f i) = q (siteIDs I i c))
    (i : Skin I) : starts (Output.data f g) i = q '' patches I i := by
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

def selected (b : Tag I → Face)
    (u : ∀ i c, Corner.get c (f i) = q (siteIDs I i c))
    (v : ∀ i j c l, cutIDs I i c = cutIDs I j l → c.get (g i) = l.get (g j)) :
    Selected (complex I) p q a b (H.copy f) (H.copy g) (Output.data f g) Rim.top where
  L := patches I
  N := H.address
  included i := ⟨i,rfl⟩
  samples := samples g u
  labels := fun _ _ e => Sum.inl.inj (Sum.inl.inj (Sum.inl.inj e))
  each := H.identifies
  proper i := (site_inj I (Rim.top i)).comp (H.full i).1
  unique _ _ e := (top_unique I e).symm
  before := H.before
  given i c := (H.get f i c).trans (u _ _)
  present i c := by rw [H.get,H.get]; exact written _ _ _ _
  retained i j c l e _ := by
    have k := H.common i j c l e
    refine ⟨k,?_⟩
    rw [H.get,H.get]
    exact v _ _ _ _ (congrArg (@Sum.inl (Site I) (Outer I × Bool)) k)

#print axioms selected
end Calibration
end Casing
end TriangleTree.Book.Jacket
