import SolverSampleFaces
import SolverTriangularSerialWingSorted
import SolverTriangularSerialSum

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

section
variable {k : ℕ} (J : SingleCut.Instance k)

abbrev RowFan := Σ i : A J, Fin (rowTurns i + 1)
abbrev ColFan := Σ j : B J, Fin (colTurns j + 1)
abbrev Fans := RowFan J ⊕ ColFan J
abbrev RowPages := Cut (Fintype.card (A J))
abbrev ColPages := Cut (Fintype.card (B J))
abbrev Pages := RowPages J ⊕ ColPages J
abbrev Supports := Bool ⊕ Pages J
abbrev Body := Fans J ⊕ Supports J
abbrev Labels (U : Type) := Body J ⊕ U
end

include h ord

theorem rows : Listed s (fun x => RowFan (I x)) := by
  let t := labels (fun x => A (I x))
  have b := rowPlaces (h.weaken t) (fun y => ord y.1)
    (i:=fun y => y.2) (Computes.inner s t)
  have m := Count.mul (Count.const (Computes.extend s t) 2) b.card
  exact (Serial.board h).1.sigma (B:=fun _ i => Fin (rowTurns i+1))
    (Listed.fin (Count.add (Count.sub m (Count.const _ 1)) (Count.const _ 1)))

theorem cols : Listed s (fun x => ColFan (I x)) := by
  let t := labels (fun x => B (I x))
  have b := colPlaces (h.weaken t) (fun y => ord y.1)
    (j:=fun y => y.2) (Computes.inner s t)
  have m := Count.mul (Count.const (Computes.extend s t) 2) b.card
  exact (Serial.board h).2.1.sigma (B:=fun _ j => Fin (colTurns j+1))
    (Listed.fin (Count.add (Count.sub m (Count.const _ 1)) (Count.const _ 1)))

omit ord in
theorem supports : Listed s (fun x => Supports (I x)) :=
  (Listed.bool s).sum ((Listed.fin (Count.sub (Serial.board h).1.card (Count.const s 1))).sum
    (Listed.fin (Count.sub (Serial.board h).2.1.card (Count.const s 1))))

theorem body : Listed s (fun x => Body (I x)) :=
  ((rows h ord).sum (cols h ord)).sum (supports h)

theorem all {U : Ω → Type} [∀ x, Layout (U x)] [∀ x, SerialTag (U x)] (e : Listed s U) :
    Listed s (fun x => Labels (I x) (U x)) :=
  (body h ord).sum e

#print axioms body
#print axioms all
end TriangleTree.Book.Output
