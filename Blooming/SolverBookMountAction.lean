import SolverBookAssigned
import SolverBookPressed
import SolverWingProductRead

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

variable (v : Blade I → ℝ) (θ : ℝ)

theorem rowAction (i : A I) :
    ambient S T v θ (.inl (some i)) = compose (ambient S T v θ (.inl none))
      (rollPlace (rowAxis S i) (rowOrigin S i) (v (.inl i))) := by
  change compose (opened (binding I S T) θ) (press .left r (orderL I i).val
    (rowRate S i) (v (.inl i))) = _
  rw [press,interceptAt,SaddleKin.Side.base,one_mul]
  rfl

theorem colAction (i : B I) :
    ambient S T v θ (.inr (some i)) = compose (ambient S T v θ (.inr none))
      (rollPlace (colAxis T i) (colOrigin T i) (v (.inr i))) := by
  change press .right r (orderR I i).val (colRate T i) (v (.inr i)) = _
  rw [press,interceptAt,SaddleKin.Side.base,neg_one_mul]
  rfl

#print axioms rowAction
#print axioms colAction
end TriangleTree.Book.Clear
