import SolverFanWriteBlock
import SolverBookAddressSew

noncomputable section
namespace TriangleTree.Book.Jacket
open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open FreeNet.Distributed.Twelve.ShellScale.Code
open Complexity Bridge.GateInit Bridge
open FiniteDrawing.Compile.Serial (Computes)
open Serial (Layout labels code Listed)
open Output (family vector_lift vector_cases vector_eq)
open SaddleShell (Point mix3)
open SaddleKin (V point coords)
open scoped Classical
set_option maxHeartbeats 230000
set_option synthInstance.maxSize 512
set_option maxRecDepth 4096
set_option synthInstance.maxHeartbeats 100000
variable {X : Type} {s : X → Word}
  {μ : X → ℝ} {n : X → ℕ}

open Comparisons Comparisons.Wing FanSample
open Output (Fans RowFan ColFan)
namespace Casing
variable {k : X → ℕ} {I : ∀ x, SingleCut.Instance (k x)}
    {C : ∀ x, Casing (I x) (μ x)}

structure Read (s : X → Word) (C : ∀ x, Casing (I x) (μ x)) : Prop where
  left : Block.Read s (fun x => (C x).L)
  right : Block.Read s (fun x => (C x).R)
  rows : Block.Read (family s (fun x => A (I x))) (fun y => (C y.1).rows y.2)
  cols : Block.Read (family s (fun x => B (I x))) (fun y => (C y.1).cols y.2)

abbrev Skipped {l : ℕ} (J : SingleCut.Instance l) := Fin (2*Fintype.card (B J)+2)

namespace Read
variable (h : Casing.Read s C)
include h

theorem right_lift (b : Bool) :
    VectorData (family s (fun x => Skipped (I x)))
      (fun y => point ((C y.1).vertex (depth b) (.inr (.inr y.2)))) := by
  let p := labels (fun x => Skipped (I x))
  have m : Count s (fun x => 2*Fintype.card (B (I x))) :=
    (Count.sub h.right.size (Count.const _ 4)).change fun x =>
      congrArg Bridge.Emit.ones (by dsimp; omega)
  have z : Count (Computes.extend s p) (fun y => y.2.val) := Computes.inner s p
  refine h.right.pin Sigma.fst (Computes.outer s p)
    (fun y => insertR (I y.1) y.2) ?_ b
  apply (Count.branch (Count.lt z (m.weaken p)) z (Count.add z (Count.const _ 2))).change
  rintro ⟨x,j⟩
  change Bridge.Emit.ones (if j.val < 2*Fintype.card (B (I x)) then j.val else j.val+2) =
    Bridge.Emit.ones (insertR (I x) j).val
  unfold insertR
  split <;> rfl

theorem row_lift (b : Bool) :
    VectorData (family s (fun x => RowFan (I x)))
      (fun y => point ((C y.1).vertex (depth b) (.inl (.inl y.2)))) := by
  let p := labels (fun x => RowFan (I x))
  have z : Computes (Computes.extend s p) (fun y => pairWords (code y.2.1) (code y.2.2)) :=
    Computes.inner s p
  have w : Count (Computes.extend s p) (fun y => y.2.2.val) := z.snd
  exact h.rows.pin (Y:=Sigma (fun x => RowFan (I x))) (fun y => ⟨y.1,y.2.1⟩) ((Computes.outer s p).pair z.fst)
    (fun y => ⟨y.2.2.val+2,by dsimp only; omega⟩) (Count.add w (Count.const _ 2)) b

theorem col_lift (b : Bool) :
    VectorData (family s (fun x => ColFan (I x)))
      (fun y => point ((C y.1).vertex (depth b) (.inl (.inr y.2)))) := by
  let p := labels (fun x => ColFan (I x))
  have z : Computes (Computes.extend s p) (fun y => pairWords (code y.2.1) (code y.2.2)) :=
    Computes.inner s p
  have w : Count (Computes.extend s p) (fun y => y.2.2.val) := z.snd
  exact h.cols.pin (Y:=Sigma (fun x => ColFan (I x))) (fun y => ⟨y.1,y.2.1⟩) ((Computes.outer s p).pair z.fst)
    (fun y => ⟨y.2.2.val+2,by dsimp only; omega⟩) (Count.add w (Count.const _ 2)) b

theorem layer (b : Bool) :
    VectorData (family s (fun x => Identifier (I x)))
      (fun y => point ((C y.1).vertex (depth b) y.2)) := by
  refine vector_cases (s:=s) (A:=fun x => Fans (I x))
    (B:=fun x => LeftIndex (I x) ⊕ Skipped (I x))
    (fun x i => point ((C x).vertex (depth b) i)) ?_ ?_
  · exact vector_cases (s:=s) (A:=fun x => RowFan (I x)) (B:=fun x => ColFan (I x))
      (fun x i => point ((C x).vertex (depth b) (.inl i))) (h.row_lift b) (h.col_lift b)
  exact vector_cases (s:=s) (A:=fun x => LeftIndex (I x)) (B:=fun x => Skipped (I x))
    (fun x i => point ((C x).vertex (depth b) (.inr i))) (h.left.corners b) (h.right_lift b)

#print axioms layer
end Read
end Casing
end TriangleTree.Book.Jacket
