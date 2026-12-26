import SolverSmallSame

noncomputable section
namespace TriangleTree.SmallTest
open Finset Bridge.Workspace Bridge.Workspace.Triangular.BoxCut
open FiniteDrawing.FiniteZero.Thom
open scoped Classical
set_option maxHeartbeats 200000

open Set LeanCanny LeanCanny.ETR Complexity Bridge.GateInit
open FiniteDrawing.FiniteZero.Boundary

structure Scheme {k : ℕ} (Q : (Fin k → ℝ) → ℝ → Prop) where
  n : ℕ
  term : Term
  residual : (Fin (1+k) → ℝ) → (Fin n → ℝ) → ℝ
  eval : ∀ p t w y, term.eval (Syntax.env p t w y) = residual p w
  nonneg : ∀ p w, 0 ≤ residual p w
  tests : ∀ z x, Q z x ↔ ∃ w, residual (join (1+k) z (line x)) w = 0

variable {k : ℕ} {Q : (Fin k → ℝ) → ℝ → Prop} (D : Scheme Q)

def locus (z : Fin k → ℝ) : Set (Fin 1 → ℝ) :=
  feasible (fun p => D.residual (join (1+k) z p))

theorem finite_table :
    ∃ M N c, Projected 1 k M N c (locus D) := by
  let s : Unit → Word := fun _ => []
  obtain ⟨M,N,c,_,_,_,v⟩ := project
    (a:=fun _ => 1) (k:=fun _ => k) (d:=fun _ => 1+k) (n:=fun _ => D.n)
    (f:=fun _ => D.term) (F:=fun _ => D.residual)
    (Space.unaryConst s (1+k)) (Space.unaryConst s D.n) (Space.poly (const_poly _))
    (fun _ => rfl) (fun _ => D.eval) (fun _ => D.nonneg)
  exact ⟨M (),N (),c (),v ()⟩

#print axioms finite_table
end TriangleTree.SmallTest
