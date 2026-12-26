import GateCompare
import SolverShellShiftRecords
import BoundedFold
noncomputable section
namespace ContinuousBlooming.Drawings.Integer.Gate
open SaddleShell FiniteDrawing
open scoped Classical
set_option maxHeartbeats 500000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 100000
open Complexity
open Bridge.Emit (ones)
open FreeNet.Distributed.Twelve.ShellScale.Code (Flag Count)
open FiniteDrawing.Compile.Serial (Computes)
open Triangles (solid)
variable {X Y : Type} {s : X → Word} {t : Y → Word} {n : X → ℕ}

open ConvexUnfolding
open SectionF.RegisteredIteration SectionF.RegisteredListFold
open SectionI.Reg (budgetedW budgetedW_spec budgetedW_polyTime)
open SectionE.RegisteredPairMaps
open FreeNet.Distributed.Twelve.ShellScale.Code (encodeMap)

abbrev RelationOn (n : ℕ) := Fin n → Fin n → Prop

def rowCode {m : ℕ} (f : Fin m → Word) := Binary.pack f (List.finRange m)
def encodeRel {m : ℕ} (A : RelationOn m) :=
  rowCode (fun i => rowCode (fun j => [decide (A i j)]))

def Test (s : X → Word) (A : ∀ x, RelationOn (n x)) :=
  ∀ {Y : Type} {t : Y → Word} (v : Y → X) (i j : ∀ y, Fin (n (v y))),
    Computes t (fun y => s (v y)) → Index t i → Index t j → Flag t (fun y => A (v y) (i y) (j y))

theorem writeRow (u : Count s n) (w : ∀ x, Fin (n x) → Word)
    (k : ∀ {Y : Type} {t : Y → Word} (v : Y → X) (i : ∀ y, Fin (n (v y))),
      Computes t (fun y => s (v y)) → Index t i → Computes t (fun y => w (v y) (i y))) :
    Computes s (fun x => rowCode (w x)) :=
  encodeMap w u.range (k (Y:=Σ x, Fin (n x)) Sigma.fst (fun p => p.2)
    (Computes.outer s (Computes.num (n:=n))) (Computes.inner s (Computes.num (n:=n))))

theorem readRow {w : ∀ x, Fin (n x) → Word} (u : Computes s (fun x => rowCode (w x)))
    {i : ∀ x, Fin (n x)} (a : Index s i) : Computes s (fun x => w x (i x)) := by
  apply ((u.pair a).map nthWord_polyTime).change
  intro x
  let r : Fin (List.finRange (n x)).length := ⟨(i x).val,by simp⟩
  have h := Compile.Indexed.lookup (w x) (List.finRange _) r
  exact h.trans (congrArg (w x) (by rw [List.get_eq_getElem,List.getElem_finRange];exact Fin.ext rfl))

variable {A : ∀ x, RelationOn (n x)}

theorem Test.write (a : Test s A) (u : Count s n) : Computes s (fun x => encodeRel (A x)) := by
  unfold encodeRel
  apply writeRow u
  intro Y t v i c b
  apply writeRow (u.lift v c)
  intro Z r w j h d
  exact (a (fun z => v (w z)) _ j (c.lift w h) (indexLift b w h) d).run

theorem scan (a : Computes s (fun x => encodeRel (A x))) : Test s A := by
  intro Y t v i j c b d
  exact Flag.ofTest (readRow (readRow (a.lift v c) b) d)

theorem row_length {α : Type} (w : α → Word) (u : ℕ) (h : ∀ i, (w i).length = u)
    (l : List α) : (Binary.pack w l).length = l.length * (2*u+1) := by
  induction l with
  | nil => rw [List.length_nil,Nat.zero_mul];rfl
  | cons i l b =>
    change (pairWords (w i) (Binary.pack w l)).length = _
    rw [Complexity.pairWords_length,b,h,List.length_cons,Nat.succ_mul l.length,Nat.add_comm]

theorem length_eq {m : ℕ} (A : RelationOn m) :
    (encodeRel A).length = m * (2*(m*(2*1+1))+1) := by
  unfold encodeRel rowCode
  apply (row_length _ (m*(2*1+1)) ?_ _).trans (by rw [List.length_finRange])
  intro i
  rw [row_length _ 1 (by intros;rfl),List.length_finRange]

end ContinuousBlooming.Drawings.Integer.Gate
end
