import SolverWingObserve
import SolverWingDimensions

namespace TriangleTree.Comparisons.Local
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 400000

open FreeNet.Distributed.Twelve.ShellScale.Code
open Complexity
open FiniteDrawing.Compile.Serial (Computes)
variable {X : Type} {s : X → Word}

variable {n : X → ℕ} {i : ∀ x, Fin (n x)} {a : ∀ x, Fin (n x) → Fin (n x) → Prop}

theorem assignment_read (room : ∀ x, 26 ≤ n x)
    (h : Count s n) (k : Count s (fun x => (i x).val))
    (bit : ∀ p q, Count s p → Count s q →
      Flag s (fun x => ∃ u v : Fin (n x), u.val = p x ∧ v.val = q x ∧ a x u v)) :
    Count s (fun x => (assignment (room x) (a x) (i x)).val) := by
  have left := offset_read (i:=i) h k
  have size := length_read (i:=i) h k
  have inside := Count.sub k left
  have w (u v) : Flag s (fun x => window (a x) (offset (i x)) u v) :=
    bit _ _ (left.add (Count.const s u)) (left.add (Count.const s v))
  have answer := pick_read (a:=fun x => window (a x) (offset (i x))) size inside
    (fun x => (spec (room x) (i x)).2.1) (fun x => (localIndex (room x) (i x)).isLt) w
  exact (left.add answer).change fun x =>
    congrArg Bridge.Emit.ones (value (room x) (a x) (i x)).symm

#print axioms assignment_read
end
end TriangleTree.Comparisons.Local
