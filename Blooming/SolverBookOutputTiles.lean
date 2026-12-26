import SolverBookOutputMarks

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

namespace Marks
variable (h : Marks s n u)
include h

theorem cap (d : Side) {j : Ω → ℕ} (v : Count s j)
    (l : ∀ x, upper d (n x) ≤ j x) (a : ∀ x, j x ≤ 2*n x+2) :
    PageData s (fun x => face (u x) (.cap (d:=d) (n:=n x) (j x) (l x) (a x))) := by
  have p := h.atMark (Count.const s 0) (fun _ => by omega)
  have q := h.atMark v (fun x => by have := a x; omega)
  have z := h.atMark (Count.add v (Count.const s 1)) (fun x => by have := a x; omega)
  cases d
  · exact ⟨p,q,z⟩
  exact ⟨p,z,q⟩

theorem hub (d : Side) :
    PageData s (fun x => face (u x) (spine d (n x))) :=
  h.cap d (h.high d) (fun _ => le_rfl) (fun x => (limits d (n x)).2.trans (Nat.le_succ _))

theorem wing (d : Side) {k : ∀ x, Cut (n x)} (v : Count s (fun x => (k x).val)) :
    PageData s (fun x => face (u x) (.wing (d:=d) (k x))) := by
  have l : Count s (fun x => start (k x)) := Count.half (Count.add v (Count.const _ 1))
  have y : Count s (fun x => stop (k x)) := Count.sub h.size (Count.half v)
  have b : Count s (fun x => tip (k x)) :=
    Count.branch (Count.eq (Count.parity v) (Count.const _ 0))
      (Count.add l (Count.const _ 1)) (Count.sub y (Count.const _ 1))
  exact ⟨h.station d b,h.station d l,h.station d y⟩

theorem bar (d : Side) {i : ∀ x, Fin (n x)} (v : Count s (fun x => (i x).val)) :
    PageData s (fun x => face (u x) (.bar (d:=d) (i x))) := by
  have a := Count.mul (Count.const s 2) v
  exact ⟨h.station d (Count.add v (Count.const _ 1)),
    h.atMark a (fun x => by have := (i x).isLt; omega),
    h.atMark (Count.add a (Count.const _ 1)) (fun x => by have := (i x).isLt; omega)⟩

theorem lip : PageData s (fun x => face (u x) (.lip (n:=n x) (d:=.left) rfl)) :=
  ⟨h.atMark h.twice (fun _ => by omega),
   h.atMark (Count.sub h.twice (Count.const s 1)) (fun _ => by omega),
   h.atMark (Count.add h.twice (Count.const s 1)) (fun _ => by omega)⟩

#print axioms hub
#print axioms wing
#print axioms bar
#print axioms lip
end Marks
end TriangleTree.Book.Output
