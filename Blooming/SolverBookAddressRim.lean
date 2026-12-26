import SolverBookAddressEnds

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

include h ord

theorem row_size {i : ∀ x, A (I x)} (k : Computes s (fun x => code (i x))) :
    Count s (fun x => rowTurns (i x)+2) := by
  have b := rowPlaces h ord (i:=i) k
  have v := Count.mul (Count.const _ 2) b.card
  exact Count.add (Count.sub v (Count.const _ 1)) (Count.const _ 2)

theorem col_size {i : ∀ x, B (I x)} (k : Computes s (fun x => code (i x))) :
    Count s (fun x => colTurns (i x)+2) := by
  have b := colPlaces h ord (j:=i) k
  have v := Count.mul (Count.const _ 2) b.card
  exact Count.add (Count.sub v (Count.const _ 1)) (Count.const _ 2)

theorem rim_fan (b : Bool) :
    Read (A:=fun x => Fans (I x)) s
      (fun x i => code (Casing.rimIDs (I x) (.inl (.inl i)) b)) := by
  refine either (s:=s) (A:=fun x => RowFan (I x)) (B:=fun x => ColFan (I x)) _ ?_ ?_
  · let c := labels (fun x => RowFan (I x))
    have y : Computes (Computes.extend s c) (fun z => pairWords (code z.2.1) (code z.2.2)) :=
      Computes.inner s c
    have w := row_size (h.weaken c) (fun z => ord z.1) (i:=fun z => z.2.1) y.fst
    have g : Count (Computes.extend s c) (fun z => z.2.2.val) := y.snd
    exact row_id (h.weaken c) (i:=fun z => z.2.1)
      (j:=fun z => Casing.endpoint (Border.turn z.2.2) b) y.fst
      (at_end b w (i:=fun z => Border.turn z.2.2) (Count.add g (Count.const _ 1)))
  let c := labels (fun x => ColFan (I x))
  have y : Computes (Computes.extend s c) (fun z => pairWords (code z.2.1) (code z.2.2)) :=
    Computes.inner s c
  have w := col_size (h.weaken c) (fun z => ord z.1) (i:=fun z => z.2.1) y.fst
  have g : Count (Computes.extend s c) (fun z => z.2.2.val) := y.snd
  exact col_id (h.weaken c) (i:=fun z => z.2.1)
    (j:=fun z => Casing.endpoint (Border.turn z.2.2) b) y.fst
    (at_end b w (i:=fun z => Border.turn z.2.2) (Count.add g (Count.const _ 1)))

theorem rim_return (b : Bool) :
    Read (A:=fun x => A (I x) ⊕ B (I x)) s
      (fun x i => code (Casing.rimIDs (I x) (.inl (.inr i)) b)) := by
  refine either (s:=s) (A:=fun x => A (I x)) (B:=fun x => B (I x)) _ ?_ ?_
  · let c := labels (fun x => A (I x))
    have y := Computes.inner s c
    have w := row_size (h.weaken c) (fun z => ord z.1) (i:=fun z => z.2) y
    exact row_id (h.weaken c) (i:=fun z => z.2)
      (j:=fun _ => Casing.endpoint (Fin.last _) b) y
      (at_end b w (i:=fun _ => Fin.last _) w)
  let c := labels (fun x => B (I x))
  have y := Computes.inner s c
  have w := col_size (h.weaken c) (fun z => ord z.1) (i:=fun z => z.2) y
  exact col_id (h.weaken c) (i:=fun z => z.2)
    (j:=fun _ => Casing.endpoint (Fin.last _) b) y
    (at_end b w (i:=fun _ => Fin.last _) w)

theorem rim (b : Bool) :
    Read (A:=fun x => Cover.Outer (I x)) s (fun x i => code (Casing.rimIDs (I x) i b)) := by
  refine either (s:=s) (A:=fun x => Fans (I x) ⊕ (A (I x) ⊕ B (I x)))
    (B:=fun x => Cover.BorderL (I x) ⊕ Cover.BorderR (I x)) _ ?_ (end_support h b)
  exact either (s:=s) (A:=fun x => Fans (I x)) (B:=fun x => A (I x) ⊕ B (I x))
    (fun x i => code (Casing.rimIDs (I x) (.inl i) b)) (rim_fan h ord b) (rim_return h ord b)

theorem direction :
    Read (A:=fun x => Cover.Outer (I x)) s (fun x i => [(Cover.select (I x) i).1]) := by
  apply ((port h ord).choose (Computes.const _ [true]) (Computes.const _ [false])).change
  rintro ⟨x,i⟩
  change (if (branchCode (I x) i).headD false then [true] else [false]) = [(Cover.select (I x) i).1]
  unfold branchCode Rim.port
  cases (Cover.select (I x) i).1 <;> rfl

theorem edge_names (b : Bool) :
    Read (A:=fun x => Cover.Outer (I x)) s (fun x i => code (Casing.edgeIDs (I x) i b)) := by
  apply ((direction h ord).choose (rim h ord (!b)) (rim h ord b)).change
  rintro ⟨x,i⟩
  let F := fun v => code (Casing.rimIDs (I x) i v)
  have aa (a : Bool) : (if a then F (!b) else F b) = F (if a then !b else b) := by
    cases a <;> rfl
  exact aa (Cover.select (I x) i).1

#print axioms direction
#print axioms edge_names
end TriangleTree.Book.Development.Address
