import SolverBookOutputTags
import SolverFanPlanBook
import SolverWingPhysicalSteps

noncomputable section
namespace TriangleTree.Book.Output.CutBook
open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open Comparisons Comparisons.Wing FanSample Attach
open Clear (Driven ambient first finish rowTrim colTrim)
open Clear.Order.Layout (Tile face spine PinsL PinsR)
open FanSample.Clip (Interval)
open TriangleTree.Blade.Joint (Entry Corners PrivateInteriors)
open Crossing.Strip.PageFace (atLevel atBar)
open scoped Classical
set_option maxHeartbeats 380000
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 100000

variable {k : ℕ} {I : SingleCut.Instance k} {r δ : ℝ}
    (F : CutBook I) (S : Space r (Fintype.card (A I)))
    (T : Space r (Fintype.card (B I))) (w : |δ| ≤ 3) (t : ℝ)

def entry (i : Tag I) : Entry (F.start S T w t) where
  label := i
  model := F.material S T w i
  start := ambient S T (Front.dial r (home I)) (first S T t) (slot I i)
  home := rfl

theorem drives (i : Tag I) :
    Driven S T (first S T t) (slot I i) (F.stop S T w) (F.entry S T w t i) :=
  ⟨rfl,rfl⟩

def onLeft (x : Tile .left (Fintype.card (A I))) :=
  F.entry S T w t (tag I (.inr (.inl x)))

def onRight (x : Tile .right (Fintype.card (B I))) :=
  F.entry S T w t (tag I (.inr (.inr x)))

theorem leftDriven (x : Tile .left (Fintype.card (A I))) :
    Driven S T (first S T t) (.inl none) (F.stop S T w) (F.onLeft S T w t x) := by
  have z := F.drives S T w t (tag I (.inr (.inl x)))
  rw [(F.leftName S T w x).2] at z
  exact z

theorem rightDriven (x : Tile .right (Fintype.card (B I))) :
    Driven S T (first S T t) (.inr none) (F.stop S T w) (F.onRight S T w t x) := by
  have z := F.drives S T w t (tag I (.inr (.inr x)))
  rw [(F.rightName S T w x).2] at z
  exact z

def layout (I : SingleCut.Instance k) : Crossing.Fans.Layout I (Tag I) where
  addrL i j := tag I (.inl (.inl ⟨i,j⟩))
  addrR i j := tag I (.inl (.inr ⟨i,j⟩))
  separate _ _ _ _ e := by cases e

theorem injective (I : SingleCut.Instance k) : Function.Injective (layout I).addr := by
  have e (x : Fans I) : (layout I).addr x = tag I (.inl x) := by cases x <;> rfl
  intro x y w
  rw [e,e] at w
  exact Sum.inl.inj ((numbering I).symm.injective w)

theorem distinct :
    (F.onLeft S T w t (spine .left _)).label ≠ (F.onRight S T w t (spine .right _)).label := by
  intro e
  change tag I (.inr (.inl (spine .left _))) = tag I (.inr (.inr (spine .right _))) at e
  have v : (Sum.inr (.inl (spine .left _)) : Piece I) = .inr (.inr (spine .right _)) :=
    (numbering I).symm.injective e
  cases v

#print axioms injective
#print axioms distinct
end TriangleTree.Book.Output.CutBook
