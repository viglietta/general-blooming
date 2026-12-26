import SolverFanJointInitial
import SolverWingSuffices

noncomputable section
namespace TriangleTree.Crossing.Fans
open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open Comparisons Comparisons.Wing Book.Attach
open Blade (Chain Isometric)
open Blade.Joint
open FanSample (rowChart colChart rowTurns colTurns bound)
open SaddleShell (Placement)
open scoped Classical
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 420000

variable {ι U : Type} [TopologicalSpace U] {k : ℕ}
    {I : SingleCut.Instance k} {r : ℝ}
    {S : Space r (Fintype.card (A I))} {T : Space r (Fintype.card (B I))}

namespace Reading
variable {a : Layout I ι} {F : U → ι → Face} {b : BoardSize I r (bound I)}
    (H : Reading S T a F b)

theorem follows (D : Controls U I S T) {E : U → Placement}
    (ce : ContinuousAtPoints E)
    (L : ∀ x i, F x (a.addrL i 0) = transport (E x)
      (Controls.applyTo (D.leftFace x i) ((rowChart S T b.modest i).chain.face 0)))
    (R : ∀ x j, F x (a.addrR j 0) = transport (E x)
      (Controls.applyTo (D.rightFace x j) ((colChart S T b.modest j).chain.face 0))) :
    D.Follows (fun x => (H.system x).back (E x)) b := by
  refine ⟨fun i => pose_moving (C := fun x => (H.system x).left i) ce (H.movingL i),
    fun j => pose_moving (C := fun x => (H.system x).right j) ce (H.movingR j),
    ?_,?_,?_,?_⟩
  · exact fun x i => (((H.system x).left i).back_isometric (E x)).link (H.rigidL x i)
  · exact fun x j => (((H.system x).right j).back_isometric (E x)).link (H.rigidR x j)
  · exact fun x i => unplace_applied (L x i)
  exact fun x j => unplace_applied (R x j)

#print axioms follows
end Reading
end TriangleTree.Crossing.Fans
