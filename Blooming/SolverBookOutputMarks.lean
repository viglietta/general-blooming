import SolverBookOutputBits
import SolverSampleLayoutCode

noncomputable section
namespace TriangleTree.Book.Output
open FreeNet.Distributed.Twelve.ShellScale.Code
open Complexity Bridge
open FiniteDrawing.Compile.Serial (Computes)
open SaddleKin (V Side point)
open Attach (PageData)
open FanSample.Deck (Pt)
open Balance.Zigzag
open Clear.Order.Layout (Tile upper rep limits bound face spine decode)
open scoped Classical
set_option maxHeartbeats 155000
set_option synthInstance.maxSize 512
variable {Ω : Type} {s : Ω → Word} {n : Ω → ℕ} {u : Ω → ℕ → Pt}

structure Marks (s : Ω → Word) (n : Ω → ℕ) (u : Ω → ℕ → Pt) : Prop where
  size : Count s n
  table : VectorData (family s (fun x => Fin (2 * n x + 4))) (fun y => point (u y.1 y.2.val))

namespace Marks

variable (h : Marks s n u) {j : Ω → ℕ}

include h

theorem atIndex {Y : Type} {v : Y → Word} (p : Y → Ω)
    (b : Computes v (fun y => s (p y))) {k : Y → ℕ}
    (c : Count v k) (a : ∀ y, k y < 2*n (p y)+4) :
    VectorData v (fun y => point (u (p y) (k y))) :=
  vector_lift h.table (fun y => ⟨p y,⟨k y,a y⟩⟩) (b.pair c)

theorem atMark (c : Count s j) (a : ∀ x, j x < 2*n x+4) :
    VectorData s (fun x => point (u x (j x))) :=
  h.atIndex id (Computes.source s) c a

theorem lift {Y : Type} {v : Y → Word} (p : Y → Ω)
    (b : Computes v (fun y => s (p y))) :
    Marks v (fun y => n (p y)) (fun y => u (p y)) := by
  let d := Serial.labels (fun y => Fin (2*n (p y)+4))
  exact ⟨h.size.lift p b,
    h.atIndex (Y:=Sigma (fun y => Fin (2*n (p y)+4))) (fun y => p y.1) (b.weaken d) (k:=fun y => y.2.val)
      (Computes.inner v d) (fun y => y.2.isLt)⟩

theorem twice : Count s (fun x => 2*n x) := Count.mul (Count.const s 2) h.size

theorem high (d : Side) : Count s (fun x => upper d (n x)) := by
  cases d
  · exact Count.add h.twice (Count.const s 1)
  exact h.twice

theorem station (d : Side) (c : Count s j) :
    VectorData s (fun x => point (u x (rep d (n x) (j x)))) := by
  have a := Count.branch (Count.lt c h.size) (Count.mul (Count.const s 2) c) (h.high d)
  refine h.atMark (j:=fun x => rep d (n x) (j x)) a ?_
  intro x
  have v := bound d (n x) (j x)
  have y := limits d (n x)
  omega

#print axioms station
#print axioms lift
end Marks
end TriangleTree.Book.Output
