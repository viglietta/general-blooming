import SolverBookOutputBits
import SolverBookOutputLabels

noncomputable section
namespace TriangleTree.Book.Output
open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open FreeNet.Distributed.Twelve.ShellScale.Code
open Complexity Bridge
open FiniteDrawing.Compile.Serial (Computes)
open Comparisons Comparisons.Wing FanSample Attach Balance.Zigzag
open Serial (Listed Layout labels code)
open scoped Classical
set_option maxHeartbeats 185000
set_option synthInstance.maxSize 512
variable {Ω : Type} {s : Ω → Word} {n : Ω → ℕ} {I : ∀ x, SingleCut.Instance (n x)}
    (h : Computes s (fun x => NCLWord.encode (I x))) (ord : ∀ x, Serial.Policy (I x))

structure Parts (s : Ω → Word) (I : ∀ x, SingleCut.Instance (n x))
    (f : ∀ x, Body (I x) → Face) : Prop where
  row : PageData (family s (fun x => RowFan (I x))) (fun y => f y.1 (.inl (.inl y.2)))
  col : PageData (family s (fun x => ColFan (I x))) (fun y => f y.1 (.inl (.inr y.2)))
  left : PageData s (fun x => f x (.inr (.inl false)))
  right : PageData s (fun x => f x (.inr (.inl true)))
  rowPages : PageData (family s (fun x => RowPages (I x)))
    (fun y => f y.1 (.inr (.inr (.inl y.2))))
  colPages : PageData (family s (fun x => ColPages (I x)))
    (fun y => f y.1 (.inr (.inr (.inr y.2))))

variable {f : ∀ x, Body (I x) → Face}

theorem Parts.fans (p : Parts s I f) :
    PageData (family s (fun x => Fans (I x))) (fun y => f y.1 (.inl y.2)) :=
  pages (A:=fun x => RowFan (I x)) (B:=fun x => ColFan (I x))
    (fun x i => f x (.inl i)) p.row p.col

theorem Parts.sheets (p : Parts s I f) :
    PageData (family s (fun x => Pages (I x))) (fun y => f y.1 (.inr (.inr y.2))) :=
  pages (A:=fun x => RowPages (I x)) (B:=fun x => ColPages (I x))
    (fun x i => f x (.inr (.inr i))) p.rowPages p.colPages

theorem Parts.deck (p : Parts s I f) :
    PageData (family s (fun x => Supports (I x))) (fun y => f y.1 (.inr y.2)) :=
  pages (A:=fun _ => Bool) (B:=fun x => Pages (I x)) (fun x i => f x (.inr i))
    (hubs (fun x i => f x (.inr (.inl i))) p.left p.right) p.sheets

theorem Parts.read (p : Parts s I f) :
    PageData (family s (fun x => Body (I x))) (fun y => f y.1 y.2) :=
  pages (A:=fun x => Fans (I x)) (B:=fun x => Supports (I x)) f p.fans p.deck

variable {U : Ω → Type} [∀ x, Layout (U x)] {g : ∀ x, Labels (I x) (U x) → Face}

theorem combined (p : Parts s I (fun x i => g x (.inl i)))
    (u : PageData (family s U) (fun y => g y.1 (.inr y.2))) :
    PageData (family s (fun x => Labels (I x) (U x))) (fun y => g y.1 y.2) :=
  pages (A:=fun x => Body (I x)) (B:=U) g p.read u

#print axioms Parts.read
#print axioms combined
end TriangleTree.Book.Output
