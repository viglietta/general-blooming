import GateGraph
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


open Relation
variable {A : ∀ x, RelationOn (n x)}

variable {m : ℕ}

def prune (R : RelationOn m) : RelationOn m :=
  fun i j => R i j ∧ ∃ k, R j k ∧ i ≠ k

def Forest (R : RelationOn m) :=
  ∀ h : ℕ → Fin m, (∀ i, R (h i) (h (i+1))) → ∃ i, h i = h (i+2)

theorem escapes {R : RelationOn m} (g : prune R = R) {i j} (a : R i j) :
    ∃ h : ℕ → Fin m, (∀ i, R (h i) (h (i+1))) ∧ ∀ i, h i ≠ h (i+2) := by
  let E := {p : Fin m × Fin m // R p.1 p.2}
  have t (e : E) : ∃ k, R e.val.2 k ∧ e.val.1 ≠ k := by
    have b : prune R e.val.1 e.val.2 := by rw [g]; exact e.property
    exact b.2
  choose k b using t
  let next (e : E) : E := ⟨(e.val.2,k e),(b e).1⟩
  let r (n : ℕ) := Nat.rec (motive:=fun _ => E) ⟨(i,j),a⟩ (fun _ e => next e) n
  exact ⟨fun n => (r n).val.1,fun n => (r n).property,fun n => (b (r n)).2⟩

theorem forest_iff (B : RelationOn m) :
    Forest B ↔ ∀ i j, ¬evolve prune B (m*m) i j := by
  let R := evolve prune B
  have g : prune (R (m*m)) = R (m*m) := by
    apply stable _ _ (fun A => m*m-size A) (fun _ => Nat.sub_le _ _)
    intro C e
    have w : size (prune C) < size C := bigger (fun _ _ h => h.1) (Ne.symm e)
    have u := bound C
    omega
  constructor
  · intro h i j a
    obtain ⟨z,e,t⟩ := escapes g a
    have shrinks (k : ℕ) (x y) (f : R k x y) : B x y := by
      induction k with
      | zero => exact f
      | succ k ih => exact ih f.1
    obtain ⟨k,c⟩ := h z fun n => shrinks _ _ _ (e n)
    exact t k c
  intro u z e
  by_contra! v
  have w (k i : ℕ) : R k (z i) (z (i+1)) := by
    induction k generalizing i with
    | zero => exact e i
    | succ k ih => exact ⟨ih i,_,ih (i+1),v i⟩
  exact u _ _ (w _ 0)

#print axioms forest_iff
end ContinuousBlooming.Drawings.Integer.Gate
end
