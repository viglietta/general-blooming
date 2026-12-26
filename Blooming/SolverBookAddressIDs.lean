import SolverBookAddressIndex

noncomputable section
namespace TriangleTree.Book.Development.Address
open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open FreeNet.Distributed.Twelve.ShellScale.Code
open Complexity Bridge.GateInit
open FiniteDrawing.Compile.Serial (Computes)
open Bridge.Emit (ones)
open Serial (Layout labels code Listed)
open Output (family plus)
open Growth (Rooted)
open scoped Classical
set_option maxHeartbeats 210000
set_option synthInstance.maxSize 512
set_option maxRecDepth 4096
variable {X : Type} {s : X → Word}

open Comparisons Comparisons.Wing FanSample
open Growth
open Output (Tag Fans RowFan ColFan RowPages ColPages Body Boundary Supports Pages)
open SaddleKin (Side)
open Clear.Order.Layout (Tile Tags spine encode decode extra)
open Balance.Zigzag (Cut)
open Bridge
variable {n : X → ℕ} {I : ∀ x, SingleCut.Instance (n x)}
    (h : Computes s (fun x => NCLWord.encode (I x))) (ord : ∀ x, Serial.Policy (I x))
open Blade.Joint (Corner)
open Jacket
open Clear.Order.Layout (indices Span rep upper)

open Casing (LeftIndex RightIndex Identifier leftID rightID rowID colID)

theorem left_id {j : ∀ x, LeftIndex (I x)} (a : Count s (fun x => (j x).val)) :
    Computes s (fun x => code (leftID (I x) (j x))) :=
  (Computes.const _ [true,false]).cat a

include h
theorem right_id {j : ∀ x, RightIndex (I x)} (a : Count s (fun x => (j x).val)) :
    Computes s (fun x => code (rightID (I x) (j x))) := by
  let k := Count.const s 2
  have l := Count.mul k (Serial.board h).1.card
  have r := Count.mul k (Serial.board h).2.1.card
  have t := (Count.eq a (Count.add r (Count.const _ 1))).choose
    ((Computes.const _ [true,false]).cat (Count.add l (Count.const _ 1)))
    ((Computes.const _ [true,true]).cat (Count.sub a k))
  have u := (Count.eq a r).choose
    ((Computes.const _ [true,false]).cat (Count.add l k)) t
  apply ((Count.lt a r).choose ((Computes.const _ [true,true]).cat a) u).change
  intro x
  simp only [rightID,List.headD_cons,decide_eq_true_eq]
  split
  · rfl
  split
  · rfl
  split <;> rfl

theorem row_id {i : ∀ x, A (I x)} {j : ∀ x, Fin (rowTurns (i x)+3)}
    (a : Computes s (fun x => code (i x))) (b : Count s (fun x => (j x).val)) :
    Computes s (fun x => code (rowID (I x) (i x) (j x))) := by
  have r := Count.mul (Count.const _ 2) (orderL_read h (i:=i) a)
  have t := (Count.eq b (Count.const _ 1)).choose
    ((Computes.const _ [true,false]).cat (Count.add r (Count.const _ 1)))
    ((Computes.const _ [false,false]).cat (a.pair (Count.sub b (Count.const _ 2))))
  apply ((Count.eq b (Count.const _ 0)).choose ((Computes.const _ [true,false]).cat r) t).change
  intro x
  simp only [rowID,List.headD_cons,decide_eq_true_eq]
  split
  · rfl
  split <;> rfl

omit h in
theorem right_small {k : ℕ} (J : SingleCut.Instance k) (v : RightIndex J)
    (m : v.val < 2*Fintype.card (B J)) :
    code (rightID J v) = [true,true] ++ ones v.val := by
  simp only [rightID,dite_eq_left m]
  rfl

theorem col_id {i : ∀ x, B (I x)} {j : ∀ x, Fin (colTurns (i x)+3)}
    (a : Computes s (fun x => code (i x))) (b : Count s (fun x => (j x).val)) :
    Computes s (fun x => code (colID (I x) (i x) (j x))) := by
  have r := Count.mul (Count.const _ 2) (orderR_read h (i:=i) a)
  have t := (Count.eq b (Count.const _ 1)).choose
    ((Computes.const _ [true,true]).cat r)
    ((Computes.const _ [false,true]).cat (a.pair (Count.sub b (Count.const _ 2))))
  apply ((Count.eq b (Count.const _ 0)).choose
    ((Computes.const _ [true,true]).cat (Count.add r (Count.const _ 1))) t).change
  intro x
  have m := (orderR (I x) (i x)).isLt
  simp only [colID,List.headD_cons,decide_eq_true_eq]
  split
  · rw [right_small _ _ (by dsimp; omega)]
  split
  · rw [right_small _ _ (by dsimp; omega)]
  rfl

include ord in
theorem identifiers :
    Listed s (fun x => Identifier (I x)) := by
  let k := Count.const s 2
  have l := Count.mul k (Serial.board h).1.card
  have r := Count.mul k (Serial.board h).2.1.card
  exact ((Output.rows h ord).sum (Output.cols h ord)).sum
    ((Listed.fin (Count.add l (Count.const _ 4))).sum (Listed.fin (Count.add r k)))

#print axioms right_id
#print axioms row_id
#print axioms col_id
#print axioms identifiers
end TriangleTree.Book.Development.Address
