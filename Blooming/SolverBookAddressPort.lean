import SolverBookAddressOuter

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

theorem extra_left {k : ℕ} (J : SingleCut.Instance k) (b : Bool) :
    branchCode J (.inr (.inl (.inr (.inr b)))) =
      if b then [false,false,true,false,true,true] else [true,true,false,true,true] := by
  change code (Rim.port (!b,Output.leftTag J
    (encode (extra .left (Fintype.card (A J)) true)))) = _
  rw [show encode (extra .left (Fintype.card (A J)) true) = .inr (.inr true) from
    Clear.Order.Layout.encode_decode .left (.inr (.inr true))]
  cases b <;> rfl

theorem fixed_left :
    Read (A:=fun _ => Unit ⊕ Bool) s
      (fun x j => branchCode (I x) (.inr (.inl (.inr j)))) := by
  refine either (s:=s) (A:=fun _ => Unit) (B:=fun _ => Bool) _ ?_ ?_
  · exact Computes.const _ [false,false,true,false,true,false]
  have b := Computes.inner s (labels (fun _ : X => Bool))
  apply (b.choose (Computes.const _ [false,false,true,false,true,true])
    (Computes.const _ [true,true,false,true,true])).change
  rintro ⟨x,j⟩
  exact (extra_left (I x) j).symm

theorem right_port :
    Read (A:=fun x => Cover.BorderR (I x)) s
      (fun x j => branchCode (I x) (.inr (.inr j))) := by
  apply (addTag (D:=fun x => Cover.BorderR (I x)) (s:=s) [false,false,true,true]).change
  rintro ⟨x,j⟩
  change _ = code (Rim.port (false,Output.rightTag (I x) (encode (Cover.portR (I x) j))))
  have e : Cover.portR (I x) j = decode .right (.inr j) := by cases j <;> rfl
  rw [e,Clear.Order.Layout.encode_decode]
  rfl

private theorem left_formula {k : ℕ} (J : SingleCut.Instance k) (j : Fin (Fintype.card (A J))) :
    branchCode J (.inr (.inl (.inl j))) =
      if j.val+1 = Fintype.card (A J) then [true,true,false,true,false]
      else [true,true,false,false] ++ code j := by
  change code (Rim.port (true,Output.leftTag J
    (encode (if j.val+1 = Fintype.card (A J) then Tile.lip rfl else Tile.bar j)))) = _
  split <;> rfl

include h in
theorem left_port :
    Read (A:=fun x => Cover.BorderL (I x)) s
      (fun x j => branchCode (I x) (.inr (.inl j))) := by
  let D := fun x => Fin (Fintype.card (A (I x)))
  refine either (s:=s) (A:=D) (B:=fun _ => Unit ⊕ Bool) _ ?_ (fixed_left (I:=I))
  have i : Count (family s D) (fun y => y.2.val) := Computes.inner s (labels D)
  have k := Count.eq (Count.add i (Count.const _ 1)) ((Serial.board h).1.card.weaken (labels D))
  apply (k.choose (Computes.const _ [true,true,false,true,false])
    (addTag (D:=D) (s:=s) [true,true,false,false])).change
  rintro ⟨x,j⟩
  change (if [decide (j.val+1 = Fintype.card (A (I x)))].headD false then
    [true,true,false,true,false] else [true,true,false,false] ++ code j) =
    branchCode (I x) (.inr (.inl (.inl j)))
  rw [left_formula]
  simp

include h ord in
theorem port :
    Read (A:=fun x => Cover.Outer (I x)) s (fun x j => branchCode (I x) j) := by
  refine either (s:=s) (A:=fun x => Fans (I x) ⊕ (A (I x) ⊕ B (I x)))
    (B:=fun x => Cover.BorderL (I x) ⊕ Cover.BorderR (I x)) _ (fan_port h ord) ?_
  exact either (s:=s) (A:=fun x => Cover.BorderL (I x))
    (B:=fun x => Cover.BorderR (I x)) (fun x j => branchCode (I x) (.inr j))
    (left_port h) (right_port (I:=I))

#print axioms right_port
#print axioms left_port
#print axioms port
end TriangleTree.Book.Development.Address
