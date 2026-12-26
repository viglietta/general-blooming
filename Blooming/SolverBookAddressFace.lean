import SolverBookAddressIDs
import SolverBookAddressUnswap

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

def baseWords {k : ℕ} (J : SingleCut.Instance k) (c : Corner) (u : Cover.Board J) :=
  code (Casing.pieceIDs J (Cover.parts J u) c)

include h

theorem marked_row (c : Corner) :
    Read (A:=fun x => RowFan (I x)) s
      (fun x i => baseWords (I x) c (.inl (.inr i))) := by
  let a := labels (fun x => RowFan (I x))
  have y : Computes (Computes.extend s a) (fun z => pairWords (code z.2.1) (code z.2.2)) :=
    Computes.inner s a
  refine row_id (h.weaken a) (i:=fun z => z.2.1)
    (j:=fun z => Casing.node (Fill.rays (n:=rowTurns z.2.1+2) (by omega)) z.2.2 c) y.fst ?_
  exact ray_index (m:=fun z : Sigma (fun x => RowFan (I x)) => rowTurns z.2.1)
    (j:=fun z => z.2.2) y.snd c

theorem marked_col (c : Corner) :
    Read (A:=fun x => ColFan (I x)) s
      (fun x i => baseWords (I x) c (.inr (.inr i))) := by
  let a := labels (fun x => ColFan (I x))
  have y : Computes (Computes.extend s a) (fun z => pairWords (code z.2.1) (code z.2.2)) :=
    Computes.inner s a
  refine col_id (h.weaken a) (i:=fun z => z.2.1)
    (j:=fun z => Casing.node (Fill.rays (n:=colTurns z.2.1+2) (by omega)) z.2.2 c) y.fst ?_
  exact ray_index (m:=fun z : Sigma (fun x => ColFan (I x)) => colTurns z.2.1)
    (j:=fun z => z.2.2) y.snd c

theorem marked_board (c : Corner) :
    Read (A:=fun x => Cover.Board (I x)) s (fun x => baseWords (I x) c) := by
  refine either (s:=s) (A:=fun x => Cover.Left (I x)) (B:=fun x => Cover.Right (I x)) _ ?_ ?_
  · refine either (s:=s) (A:=fun x => Cover.LTile (I x)) (B:=fun x => RowFan (I x)) _
      ?_ (marked_row h c)
    let u := labels (fun x => Cover.LTile (I x))
    have a := support_index .left ((Serial.board h).1.card.weaken u)
      (fun y => Casing.left_size (I y.1)) (j:=fun y => y.2) (Computes.inner s u) c
    exact (Computes.const _ [true,false]).cat a
  refine either (s:=s) (A:=fun x => Cover.RTile (I x)) (B:=fun x => ColFan (I x)) _
    ?_ (marked_col h c)
  let v := labels (fun x => Cover.RTile (I x))
  have b := support_index .right ((Serial.board h).2.1.card.weaken v)
    (fun y => Cover.right_size (I y.1)) (j:=fun y => y.2) (Computes.inner s v) c
  exact right_id (h.weaken v)
    (j:=fun y => Casing.node (Fill.hubs .right (Cover.right_size (I y.1))) y.2 c) b

theorem face_names (c : Corner) :
    Read (A:=fun x => Tag (I x)) s (fun x i => code (Casing.faceIDs (I x) i c)) := by
  let a := labels (fun x => Tag (I x))
  let p := fun y : Sigma (fun x => Tag (I x)) =>
    (⟨y.1,(Cover.labels (I y.1)).symm y.2⟩ : Sigma (fun x => Cover.Board (I x)))
  have b := (Computes.outer s a).pair (from_tag (I:=I) (s:=s))
  apply ((marked_board h c).lift p b).change
  rintro ⟨x,j⟩
  change code (Casing.pieceIDs (I x) (Cover.parts (I x)
    ((Cover.parts (I x)).symm (Output.piece (I x) j))) c) = _
  rw [Equiv.apply_symm_apply]
  rfl

#print axioms marked_board
#print axioms face_names
end TriangleTree.Book.Development.Address
