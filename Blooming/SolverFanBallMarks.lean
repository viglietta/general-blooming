import SolverFanBallProperties
import SolverFanMeshRanks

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

def axisHi : Site I :=
  (false,rightID I ⟨2*Fintype.card (B I),by omega⟩)
def axisLo : Site I :=
  (false,rightID I ⟨2*Fintype.card (B I)+1,by omega⟩)
def eastApex : Site I := (false,rightID I 0)
def westApex : Site I := (false,leftID I 0)

theorem axisHi_left :
    axisHi I = (false,leftID I ⟨2*Fintype.card (A I)+2,by omega⟩) := by
  unfold axisHi rightID
  dsimp only
  rw [dite_eq_right (by omega),ite_eq_left rfl]

theorem axisLo_left :
    axisLo I = (false,leftID I ⟨2*Fintype.card (A I)+1,by omega⟩) := by
  unfold axisLo rightID
  dsimp only
  rw [dite_eq_right (by omega),ite_eq_right (by omega),ite_eq_left rfl]

theorem eastApex_id :
    eastApex I = (false,.inr (.inr ⟨0,by omega⟩)) := by
  have a := Cover.right_size I
  unfold eastApex rightID
  dsimp only
  rw [dite_eq_left (by rw [Fin.val_zero]; omega)]
  simp only [Fin.val_zero]

theorem four : Deform.Four.distinct (axisHi I,axisLo I,eastApex I,westApex I) := by
  rw [axisHi_left,axisLo_left,eastApex_id]
  simp [Deform.Four.distinct,westApex,leftID,Fin.ext_iff]

def fixed (serial : Site I → ℕ) (e : Function.Injective serial) : Deform.Marks (Site I) :=
  Deform.Marks.numbered _ _ _ _ (four I) serial e

#print axioms fixed
end Casing
end TriangleTree.Book.Jacket
