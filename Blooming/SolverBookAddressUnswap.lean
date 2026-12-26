import SolverBookAddressSwap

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

open Output (RowEdge ColEdge)

def undo {k : ℕ} (J : SingleCut.Instance k) (t : Tag J) := code ((Cover.labels J).symm t)

theorem fan_names :
    Read (A:=fun x => Fans (I x)) s
      (fun x i => undo (I x) (.inl (.inl i))) := by
  refine either (s:=s) (A:=fun x => RowFan (I x)) (B:=fun x => ColFan (I x)) _ ?_ ?_
  · exact addTag (D:=fun x => RowFan (I x)) [false,true]
  exact addTag (D:=fun x => ColFan (I x)) [true,true]

theorem page_names :
    Read (A:=fun x => Supports (I x)) s
      (fun x i => undo (I x) (.inl (.inr i))) := by
  refine either (s:=s) (A:=fun _ => Bool) (B:=fun x => Pages (I x)) _ ?_ ?_
  · let g := labels (fun _ : X => Bool)
    apply ((Computes.inner s g).cat (Computes.const _ [false,false,true])).change
    rintro ⟨x,b⟩
    cases b
    · change [false,false,false,true] =
        false :: false :: code (spine .left (Fintype.card (A (I x))))
      rw [page_root]
    change [true,false,false,true] =
      true :: false :: code (spine .right (Fintype.card (B (I x))))
    rw [page_root]
  refine either (s:=s) (A:=fun x => RowPages (I x)) (B:=fun x => ColPages (I x)) _ ?_ ?_
  · exact addTag (D:=fun x => RowPages (I x)) [false,false,false,false]
  exact addTag (D:=fun x => ColPages (I x)) [true,false,false,false]

theorem border_names :
    Read (A:=fun x => Boundary (I x)) s
      (fun x i => undo (I x) (.inr i)) := by
  refine either (s:=s) (A:=fun x => RowEdge (I x)) (B:=fun x => ColEdge (I x)) _ ?_ ?_
  · apply (addTag (s:=s) (D:=fun x => RowEdge (I x)) [false,false,true]).change
    rintro ⟨x,i⟩
    change _ = false :: false :: code (encode (decode .left (.inr i)))
    rw [Clear.Order.Layout.encode_decode]
    rfl
  apply (addTag (s:=s) (D:=fun x => ColEdge (I x)) [true,false,true]).change
  rintro ⟨x,i⟩
  change _ = true :: false :: code (encode (decode .right (.inr i)))
  rw [Clear.Order.Layout.encode_decode]
  rfl

theorem from_tag :
    Read (A:=fun x => Tag (I x)) s
      (fun x i => code ((Cover.labels (I x)).symm i)) := by
  refine either (s:=s) (A:=fun x => Body (I x)) (B:=fun x => Boundary (I x))
    _ ?_ (border_names (I:=I))
  exact either (s:=s) (A:=fun x => Fans (I x)) (B:=fun x => Supports (I x))
    (fun x i => undo (I x) (.inl i)) (fan_names (I:=I)) (page_names (I:=I))

include h in
theorem drawing :
    Parents s (labels (fun x => Tag (I x))) (fun x => Cover.drawing (I x)) :=
  rename (D:=fun x => Cover.Board (I x)) (E:=fun x => Tag (I x)) (board h)
    (fun x => Cover.labels (I x)) (to_tag (I:=I)) (from_tag (I:=I))

#print axioms drawing
end TriangleTree.Book.Development.Address
