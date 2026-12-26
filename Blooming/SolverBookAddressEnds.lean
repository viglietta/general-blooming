import SolverBookAddressIDs
import SolverBookAddressPort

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

variable {m : X → ℕ}

theorem at_end (b : Bool) (w : Count s m) {i : ∀ x, Fin (m x+1)}
    (a : Count s (fun x => (i x).val)) :
    Count s (fun x => (Casing.endpoint (i x) b).val) := by
  cases b
  · exact a
  apply (Count.branch (Count.eq a w) (Count.const _ 0) (Count.add a (Count.const _ 1))).change
  intro x
  change ones (if (i x).val = m x then 0 else (i x).val+1) = ones ((i x)+1).val
  rw [Fin.val_add_one]
  by_cases k : i x = Fin.last (m x)
  · rw [k,Fin.val_last,ite_eq_left rfl,ite_eq_left rfl]
  rw [ite_eq_right k,ite_eq_right (show (i x).val ≠ m x from fun t => k (Fin.ext t))]

theorem odd_cost (m : X → ℕ) :
    Count (family s (fun x => Fin (m x))) (fun y => (Border.odd y.2).val) :=
  Count.add (Count.mul (Count.const _ 2)
    (Computes.inner s (labels (fun x => Fin (m x))))) (Count.const _ 1)

theorem borderL (a : Count s m) :
    Read (A:=fun x => Fin (m x) ⊕ (Unit ⊕ Bool)) s
      (fun _ j => ones (Border.left j).val) := by
  refine either (s:=s) (A:=fun x => Fin (m x)) (B:=fun _ => Unit ⊕ Bool)
    _ (odd_cost m) ?_
  refine either (s:=s) (A:=fun _ => Unit) (B:=fun _ => Bool) _ ?_ ?_
  · exact Count.mul (Count.const _ 2) (a.weaken (labels (fun _ => Unit)))
  let c := labels (fun _ : X => Bool)
  have t := Count.mul (Count.const _ 2) (a.weaken c)
  apply ((Computes.inner s c).choose (Count.add t (Count.const _ 2))
    (Count.add t (Count.const _ 3))).change
  rintro ⟨x,b⟩
  cases b <;> rfl

theorem borderR (a : Count s m) :
    Read (A:=fun x => Fin (m x) ⊕ Bool) s
      (fun _ j => ones (Border.right j).val) := by
  refine either (s:=s) (A:=fun x => Fin (m x)) (B:=fun _ => Bool) _ (odd_cost m) ?_
  let c := labels (fun _ : X => Bool)
  have t := Count.mul (Count.const _ 2) (a.weaken c)
  apply ((Computes.inner s c).choose (Count.add t (Count.const _ 3))
    (Count.add t (Count.const _ 1))).change
  rintro ⟨x,b⟩
  cases b <;> rfl

include h

theorem end_support (b : Bool) :
    Read (A:=fun x => Cover.BorderL (I x) ⊕ Cover.BorderR (I x)) s
      (fun x i => code (Casing.rimIDs (I x) (.inr i) b)) := by
  refine either (s:=s) (A:=fun x => Cover.BorderL (I x)) (B:=fun x => Cover.BorderR (I x))
    _ ?_ ?_
  · let c := labels (fun x => Cover.BorderL (I x))
    have a := (Serial.board h).1.card
    have m := Count.add (Count.mul (Count.const _ 2) a) (Count.const _ 3)
    exact (Computes.const _ [true,false]).cat
      (at_end b (m.weaken c) (i:=fun y => Border.left y.2) (borderL a))
  let c := labels (fun x => Cover.BorderR (I x))
  have a := (Serial.board h).2.1.card
  have m := Count.add (Count.mul (Count.const _ 2) a) (Count.const _ 3)
  exact right_id (h.weaken c) (j:=fun y => Casing.endpoint (Border.right y.2) b)
    (at_end b (m.weaken c) (i:=fun y => Border.right y.2) (borderR a))

theorem end_bridge (b : Bool) :
    Computes s (fun x => code (Casing.bridgeIDs (I x) b)) := by
  have a := Count.mul (Count.const _ 2) (Serial.board h).2.1.card
  exact right_id h (j:=fun x => Casing.endpoint (Border.bridge (Fintype.card (B (I x)))) b)
    (at_end b (Count.add a (Count.const _ 3))
      (i:=fun x => Border.bridge (Fintype.card (B (I x)))) (Count.add a (Count.const _ 2)))

#print axioms end_support
#print axioms end_bridge
end TriangleTree.Book.Development.Address
