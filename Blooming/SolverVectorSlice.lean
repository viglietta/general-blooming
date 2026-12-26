import SolverVectorPad
import SolverLevelCompare

namespace Bridge.Workspace.VectorRead
open Complexity LeanCanny.ETR FiniteDrawing.FiniteZero Thom Param
open Emit (ones)
open SectionTerms (locus onVector)
open scoped Classical
noncomputable section

variable {X : Type} {s : X → Word} {n : X → ℕ} {v : X → ℝ}
    {z : ∀ x, Fin (n x) → ℝ} {P h : X → Term}

theorem slice (read : VectorRead s z) (V : LevelCode s v)
    (hn : Space s (fun x => ones (n x))) (hp : Space s (fun x => (P x).toData.toBits))
    (hh : Space s (fun x => (h x).toData.toBits)) :
    Space s (fun x => [decide (z x ∈ Sweep.fiber (locus (n x) (P x)) (onVector (n x) (h x)) (v x))]) := by
  obtain ⟨M,N,c,a,hm,hN,hc,ha,eq⟩ := realize (n:=fun x => n x+2)
    (z:=fun x => pad (v x) (z x)) (padded read V) hn.unarySucc.unarySucc
  have sign := Polar.term_space (t:=fun x => sliceTerm (n x) (P x) (h x))
    (k:=fun x => n x+2) (c:=c) hn.unarySucc.unarySucc hm hN hc ha (slice_space hn hp hh)
  apply (sign.eq_bit (ExactInt.const _ 0)).change
  intro x
  simp only [List.cons.injEq,and_true]
  rw [Bool.eq_iff_iff,decide_eq_true_eq,decide_eq_true_eq,Rational.signed_zero,
    pad_eq (eq x) (Polar.point_outside _ _ _ _ _),slice_eval,← slice_zero]
  rfl

#print axioms slice
end
end Bridge.Workspace.VectorRead
