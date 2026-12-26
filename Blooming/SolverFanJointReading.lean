import SolverFanJointMeasure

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

structure Layout (I : SingleCut.Instance k) (ι : Type) where
  addrL : ∀ i : A I, Fin (rowTurns i+1) → ι
  addrR : ∀ j : B I, Fin (colTurns j+1) → ι
  separate : ∀ i j k l, addrL i k ≠ addrR j l

structure Reading (S : Space r (Fintype.card (A I))) (T : Space r (Fintype.card (B I)))
    (a : Layout I ι) (F : U → ι → Face) (b : BoardSize I r (bound I)) : Prop where
  moving : ∀ j, Book.Spine.Moving fun x => F x j
  linkedL : ∀ x i, Linked fun l => F x (a.addrL i l)
  linkedR : ∀ x j, Linked fun l => F x (a.addrR j l)
  sameL : ∀ x i l, SameLengths (F x (a.addrL i l)) ((rowChart S T b.modest i).chain.face l)
  sameR : ∀ x j l, SameLengths (F x (a.addrR j l)) ((colChart S T b.modest j).chain.face l)

namespace Reading
variable {a : Layout I ι} {F : U → ι → Face} {b : BoardSize I r (bound I)}
    (H : Reading S T a F b)

def system (x : U) : Fans I (F x) where
  left i := (H.linkedL x i).chain (rowChart S T b.modest i).chain (H.sameL x i)
  right j := (H.linkedR x j).chain (colChart S T b.modest j).chain (H.sameR x j)
  addrL := a.addrL
  addrR := a.addrR
  faceL _ _ := rfl
  faceR _ _ := rfl
  separate := a.separate

theorem movingL (i : A I) : Blade.Moving fun x => ((H.system x).left i).pose :=
  measured (F := F) (C := fun x => (H.system x).left i) (addr := a.addrL i)
    (fun _ _ => rfl) H.moving

theorem movingR (j : B I) : Blade.Moving fun x => ((H.system x).right j).pose :=
  measured (F := F) (C := fun x => (H.system x).right j) (addr := a.addrR j)
    (fun _ _ => rfl) H.moving

theorem rigidL (x : U) (i : A I) :
    Isometric ((H.system x).left i).pose (rowChart S T b.modest i).chain.pose :=
  (H.linkedL x i).isometric _ (H.sameL x i)

theorem rigidR (x : U) (j : B I) :
    Isometric ((H.system x).right j).pose (colChart S T b.modest j).chain.pose :=
  (H.linkedR x j).isometric _ (H.sameR x j)

#print axioms system
#print axioms rigidL
#print axioms movingR
end Reading
end TriangleTree.Crossing.Fans
