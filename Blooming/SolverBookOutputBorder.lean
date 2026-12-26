import SolverBookOutputTiles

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

abbrev More (n : ℕ) := Fin n ⊕ Bool

def border (d : Side) (n : ℕ) (u : ℕ → Pt) (j : More n) :=
  face u (decode (n:=n) d (.inr j))

namespace Marks
variable (h : Marks s n u)
include h

theorem wings (d : Side) :
    PageData (family s (fun x => Cut (n x)))
      (fun y => face (u y.1) (.wing (d:=d) y.2)) := by
  let z := Serial.labels (fun x => Cut (n x))
  exact (h.lift Sigma.fst (Computes.outer s z)).wing d
    (k:=fun y => y.2) (Computes.inner s z)

theorem bars (d : Side) :
    PageData (family s (fun x => Fin (n x)))
      (fun y => face (u y.1) (.bar (d:=d) y.2)) := by
  let z := Serial.labels (fun x => Fin (n x))
  exact (h.lift Sigma.fst (Computes.outer s z)).bar d
    (i:=fun y => y.2) (Computes.inner s z)

theorem ends (d : Side) :
    PageData (family s (fun _ => Bool))
      (fun y => border d (n y.1) (u y.1) (.inr y.2)) := by
  refine hubs (fun x b => border d (n x) (u x) (.inr b)) ?_ ?_
  · cases d
    · exact h.lip
    exact h.cap .right (Count.add h.twice (Count.const s 1))
      (fun x => Nat.le_succ (2*n x)) (fun _ => Nat.le_succ _)
  exact h.cap d (Count.add h.twice (Count.const s 2))
    (fun x => (limits d (n x)).2.trans (Nat.le_succ _)) (fun _ => le_rfl)

theorem more (d : Side) : PageData (family s (fun x => More (n x)))
    (fun y => border d (n y.1) (u y.1) y.2) :=
  pages (A:=fun x => Fin (n x)) (B:=fun _ => Bool) (fun x => border d (n x) (u x))
    (h.bars d) (h.ends d)

#print axioms wings
#print axioms more
end Marks
end TriangleTree.Book.Output
