import SolverBoxSyntaxLaw

namespace Bridge.Workspace.BoxSyntax
open LeanCanny.ETR FiniteDrawing.FiniteZero
open FiniteDrawing.FiniteZero.Boundary (feasible)
open FiniteDrawing.FiniteZero.Boundary.Syntax (env slot total total_eval env_low env_space)
open Extremum (box center)

open Complexity Bridge.GateInit
open Bridge.Emit (ones)
open FiniteDrawing.FiniteZero.Boundary.Syntax (total_space)

section Semantics
variable {k m : ℕ} {f h : Term} {H : (Fin k → ℝ) → ℝ}

theorem region_eq {K : Set (Fin k → ℝ)} {F : (Fin k → ℝ) → (Fin m → ℝ) → ℝ}
    (ok : Spec k m 0 f h (fun _ => F) H) (mem : ∀ x, x ∈ K ↔ ∃ a, F x a = 0) :
    feasible (cost k m 0 f h) = BoxBoundary.region K H := by
  rw [show K = {x | ∃ a, F x a = 0} from Set.ext mem]
  exact Set.ext fun p => ok.feasible_iff p

theorem family_eq {K : ℝ → Set (Fin k → ℝ)}
    {F : ℝ → (Fin k → ℝ) → (Fin m → ℝ) → ℝ}
    (ok : Spec k m 1 f h (fun p => F (p ⟨k+2,by unfold params; omega⟩)) H)
    (mem : ∀ t x, x ∈ K t ↔ ∃ a, F t x a = 0) :
    feasible (cost k m 1 f h) = BoxBoundary.familyRegion K H := by
  rw [show K = fun t => {x | ∃ a, F t x a = 0} from funext fun t => Set.ext (mem t)]
  exact Set.ext fun p => ok.feasible_iff p
end Semantics

section Tape
variable {X : Type} {s : X → Word} {k m e i : X → ℕ} {f h : X → Term}

theorem square_space (hf : Space s (fun x => (f x).toData.toBits)) :
    Space s (fun x => (square (f x)).toData.toBits) := hf.mulTerm hf

theorem minus_space (hf : Space s (fun x => (f x).toData.toBits))
    (hh : Space s (fun x => (h x).toData.toBits)) :
    Space s (fun x => (minus (f x) (h x)).toData.toBits) := by
  have neg : Space s (fun _ => (Term.const (-1)).toData.toBits) := Space.poly (const_poly _)
  exact hf.addTerm (neg.mulTerm hh)

theorem params_space (hk : Space s (fun x => ones (k x))) (he : Space s (fun x => ones (e x))) :
    Space s (fun x => ones (params (k x) (e x))) := hk.unarySucc.unarySucc.unaryAdd he

theorem vars_space (hk : Space s (fun x => ones (k x))) (hm : Space s (fun x => ones (m x))) :
    Space s (fun x => ones (vars (k x) (m x))) := ((hk.unaryAdd hm).unaryAdd hk).unarySucc

theorem side_space (hk : Space s (fun x => ones (k x))) (hm : Space s (fun x => ones (m x)))
    (he : Space s (fun x => ones (e x))) (hi : Space s (fun x => ones (i x))) :
    Space s (fun x => (side (k x) (m x) (e x) (i x)).toData.toBits) := by
  have org := (params_space hk he).unarySucc
  have a := (org.unaryAdd hi).variableTerm
  have b := (org.unaryAdd ((hk.unaryAdd hm).unaryAdd hi)).variableTerm
  have r := (Space.unaryConst s 0).variableTerm
  exact square_space (minus_space ((square_space
    (minus_space a hi.unarySucc.variableTerm)).addTerm (square_space b)) (square_space r))

theorem radius_space (hk : Space s (fun x => ones (k x))) (hm : Space s (fun x => ones (m x)))
    (he : Space s (fun x => ones (e x))) :
    Space s (fun x => (radius (k x) (m x) (e x)).toData.toBits) := by
  have addr := (params_space hk he).unarySucc.unaryAdd ((hk.unaryAdd hm).unaryAdd hk)
  exact square_space (minus_space (square_space addr.variableTerm) (Space.unaryConst s 0).variableTerm)

theorem lift_space (hk : Space s (fun x => ones (k x))) (hm : Space s (fun x => ones (m x)))
    (he : Space s (fun x => ones (e x))) (hf : Space s (fun x => (f x).toData.toBits))
    (hh : Space s (fun x => (h x).toData.toBits)) :
    Space s (fun x => (lift (k x) (m x) (e x) (f x) (h x)).toData.toBits) := by
  have sum : Space s (fun x => (total (side (k x) (m x) (e x)) (k x)).toData.toBits) := by
    apply total_space (f:=fun x => side (k x) (m x) (e x)) hk
    intro Y u x j hx hj
    exact side_space (k:=fun y => k (x y)) (m:=fun y => m (x y)) (e:=fun y => e (x y))
      (hk.lift x hx) (hm.lift x hx) (he.lift x hx) hj
  have a := (square_space hf).addTerm (square_space (minus_space hh hk.unarySucc.variableTerm))
  exact a.addTerm ((radius_space hk hm he).addTerm sum)
end Tape

#print axioms region_eq
#print axioms family_eq
#print axioms cost_nonneg
#print axioms cost_continuous
#print axioms lift_space

end Bridge.Workspace.BoxSyntax
