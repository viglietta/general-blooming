import SolverSpace

namespace Bridge.Workspace
open Complexity GateInit
open Emit (tail_poly)
open TapeSpace (InPSPACE)

variable {step : Word → Word} {n : ℕ} {x y : Word} {b : Bool}

theorem run_of_trace (h : Cycle.Trace step n x b) :
    Run (fun w => step (false :: w)) n x.tail [b] := by
  induction h with
  | finish a e =>
    simp only [List.length_cons] at a
    exact .done (by simpa using Nat.le_of_succ_le a)
      (by simp only [List.length_cons,List.length_nil]; omega) e
  | next a e _ ih =>
    simp only [List.length_cons] at a
    exact .next (by simpa using Nat.le_of_succ_le a) e ih

theorem Run.toTrace (h : Run step n x y) (eq : y = [b]) :
    Cycle.Trace (fun w => step w.tail) (n+1) (false :: x) b := by
  induction h with
  | done a _ out =>
    rw [eq] at out
    exact .finish (Nat.succ_le_succ a) out
  | next a out _ ih => exact .next (Nat.succ_le_succ a) out (ih eq)

theorem language_iff (L : Language) :
    InPSPACE L ↔ ∃ f : Word → Bool, Space (fun w => w) (fun w => [f w]) ∧
      ∀ x, L x ↔ f x = true := by
  constructor
  · intro h
    obtain ⟨g,hg,spec⟩ := TwoRows.language_hard L h
    refine ⟨fun x => SourceSpace.graph (g x),?_,
      fun x => (spec x).trans (SourceSpace.graph_iff (g x)).symm⟩
    obtain ⟨a,k,bound⟩ := polyTime_output_length hg
    obtain ⟨c,d,hb⟩ := SourceSpace.budget_poly
    have cycle : PolyTime (fun w => SourceSpace.cycle (false :: w)) :=
      SourceSpace.cycle_poly.comp (cat_poly (const_poly [false]) polyTime_id)
    exact certify (tail_poly (SourceSpace.boot_poly.comp hg)) cycle
      ((PolynomialBound.power c d).comp (PolynomialBound.power a k))
      (fun x => (run_of_trace (SourceSpace.trace (g x))).raise
        ((hb _).trans (powerBound_mono _ _ (bound x))))
  · rintro ⟨f,⟨init,step,c,k,p,q,r⟩,spec⟩
    rw [show L = (fun x => f x = true) from funext (fun x => propext (spec x))]
    exact Cycle.space (cat_poly (const_poly [false]) p) (q.comp (tail_poly polyTime_id))
      ((PolynomialBound.power c k).add (PolynomialBound.constant 1))
      (fun x => (r x).toTrace rfl)

#print axioms language_iff
end Bridge.Workspace
