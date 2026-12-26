import SolverBookAddressPage
import SolverTriangularSerialSelect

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

private theorem page_eq {d : Side} {m : ℕ} (i : Tile d m) :
    code i = [false,true] ↔ i = spine d m := by
  constructor
  · intro e
    change code (encode i) = [false,true] at e
    rw [← Clear.Order.Layout.decode_encode i]
    generalize encode i = z at e ⊢
    cases z with
    | inr j =>
      have u : (false:Bool) = true := (List.cons.inj e).1.symm
      contradiction
    | inl j =>
      cases j
      · rfl
      have u := (List.cons.inj (List.cons.inj e).2).1
      contradiction
  rintro rfl
  exact page_root _ _

theorem ordered {m : X → ℕ} (d : Side) (t : Count s m) (w : ∀ x, 0 < m x) :
    Parents s (labels (fun x => Tile d (m x))) (fun x => Page.ordered d (w x)) := by
  refine ⟨support d t w,?_⟩
  let u := labels (fun x => Tile d (m x))
  have k := Serial.compare (Computes.inner s u) (Computes.const _ [false,true])
  exact k.change (fun y => @switch _ _ _ (Classical.propDecidable _) (page_eq y.2))

include h
theorem left :
    Parents s (labels (fun x => Cover.Left (I x))) (fun x => Cover.left (I x)) := by
  let c := labels (fun x => A (I x))
  have t := (Serial.board h).1.card
  have w := fun x => (show 0 < Fintype.card (A (I x)) from Fintype.card_pos_iff.mpr ⟨.v⟩)
  refine mount (A:=fun x => Cover.LTile (I x)) (B:=fun x => A (I x)) (D:=fun _ i => Fin (rowTurns i+1))
    (s:=s) (T:=fun x => Page.ordered .left (w x))
    (F:=fun _ i => Rooted.line (rowTurns i)) (p:=fun x i => Tile.bar (orderL (I x) i))
    (ordered .left t w) (line _ _) ?_
  exact (Computes.const _ [true,false]).cat
    (orderL_read (h.weaken c) (i:=fun y => y.2) (Computes.inner s c))

theorem right :
    Parents s (labels (fun x => Cover.Right (I x))) (fun x => Cover.right (I x)) := by
  let c := labels (fun x => B (I x))
  have t := (Serial.board h).2.1.card
  let w := fun x => Cover.right_size (I x)
  refine mount (A:=fun x => Cover.RTile (I x)) (B:=fun x => B (I x))
    (D:=fun _ i => Fin (colTurns i+1))
    (s:=s) (T:=fun x => Page.ordered .right (w x))
    (F:=fun _ i => Rooted.line (colTurns i)) (p:=fun x i => Tile.bar (orderR (I x) i))
    (ordered .right t w) (line _ _) ?_
  exact (Computes.const _ [true,false]).cat
    (orderR_read (h.weaken c) (i:=fun y => y.2) (Computes.inner s c))

theorem board :
    Parents s (labels (fun x => Cover.Board (I x))) (fun x => Cover.front (I x)) := by
  refine join (A:=fun x => Cover.Left (I x)) (B:=fun x => Cover.Right (I x))
    (s:=s) (T:=fun x => Cover.left (I x)) (S:=fun x => Cover.right (I x))
    (p:=fun x => (Cover.left (I x)).root) (left h) (right h) ?_
  apply (Computes.const s [false,false,true]).change
  intro x
  change [false,false,true] = false :: code (spine .left (Fintype.card (A (I x))))
  rw [page_root]

#print axioms ordered
#print axioms board
end TriangleTree.Book.Development.Address
