import SolverWingFinite
import SolverWingLookup

namespace TriangleTree.Comparisons.Local
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 400000

open FreeNet.Distributed.Twelve.ShellScale.Code
open Complexity
open FiniteDrawing.Compile.Serial (Computes)
variable {X : Type} {s : X → Word}

abbrev Query := Fin 52 ⊕ Fin 51 ⊕ Fin 51 × Fin 51
def see (m i : ℕ) (a : ℕ → ℕ → Prop) : Query → Prop
  | .inl t => m = t.val
  | .inr (.inl t) => i = t.val
  | .inr (.inr (u,v)) => a u.val v.val

variable {m i : X → ℕ} {a : X → ℕ → ℕ → Prop}
theorem pick_read (len : Count s m) (entry : Count s i)
    (size : ∀ x, m x ≤ 51) (arg : ∀ x, i x < m x)
    (bit : ∀ u v, Flag s (fun x => a x u v)) :
    Count s (fun x => pick (m x) (a x) (i x)) := by
  have test (q : Query) : Flag s (fun x => see (m x) (i x) (a x) q) := by
    rcases q with y|y|⟨u,v⟩
    · exact Flag.eq len (Count.const s _)
    · exact Flag.eq entry (Count.const s _)
    · exact bit _ _
  apply finite_read (P:=fun x => see (m x) (i x) (a x)) test
  intro x y eq
  have l : m y = m x := (eq (.inl ⟨m x,Nat.lt_succ_of_le (size x)⟩)).mp rfl
  have b : i y = i x := (eq (.inr (.inl ⟨i x,(arg x).trans_le (size x)⟩))).mp rfl
  have e : (fun u v : Fin (m x) => a x u.val v.val) = fun u v => a y u.val v.val := by
    funext u v
    exact propext (eq (.inr (.inr (⟨_,u.isLt.trans_le (size x)⟩,⟨_,v.isLt.trans_le (size x)⟩))))
  rw [l,b,pick,pick,dite_eq_left (arg x),dite_eq_left (arg x),e]

#print axioms pick_read
end
end TriangleTree.Comparisons.Local
