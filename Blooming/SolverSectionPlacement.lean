import SolverSectionAccess
import SolverReindex

namespace Bridge.Workspace.SectionTerms
open Complexity LeanCanny.ETR FiniteDrawing.FiniteZero FiniteDrawing.FiniteZero.Sweep
open Boundary.Syntax (env slot total total_eval env_low env_space)
open BoxSyntax (square minus square_eval minus_eval params vars DataP Spatial base)
open Emit (ones)

def slotTerm (n d offset i : ℕ) : Term :=
  if i < n then .var (slot d (offset+i)) else .const 0

def applyAt (n d offset : ℕ) (P : Term) := replaceVars (slotTerm n d offset) P

def onVector (n : ℕ) (P : Term) (x : Fin n → ℝ) := P.eval (Formula.extend x)

theorem placed {n d m offset : ℕ} (p : Fin d → ℝ) (a : ℝ) (z : Fin m → ℝ) (b : ℝ)
    (P : Term) (x : Fin n → ℝ) (fit : offset+n ≤ m)
    (hx : ∀ i : Fin n, z ⟨offset+i.val,by omega⟩ = x i) :
    (applyAt n d offset P).eval (env p a z b) = onVector n P x := by
  rw [applyAt,replaceVars_eval,onVector]
  congr 1
  funext i
  by_cases lt : i < n
  · rw [slotTerm,ite_eq_left lt,Term.eval,env_space p a z b ⟨offset+i,by omega⟩]
    simpa [Formula.extend,lt] using hx ⟨i,lt⟩
  · simp [slotTerm,lt,Term.eval,Formula.extend]

def first (n : ℕ) := applyAt n (params n 0) 0
def left (n : ℕ) := applyAt n (params (n+n) 1) 0
def right (n : ℕ) := applyAt n (params (n+n) 1) n
def both (n : ℕ) (P t : Term) := pair n (left n P) (left n t) (right n P) (right n t)

variable {n : ℕ}

theorem first_eval (p : DataP n 0) (a : ℝ) (z : Spatial n 0) (b : ℝ) (P : Term) :
    (first n P).eval (env p a z b) = onVector n P (base n 0 z) :=
  placed p a z b P _ (by unfold vars; omega) (by intro i; simp [base])

theorem left_eval (p : Setup n) (a : ℝ) (z : Points n) (b : ℝ) (P : Term) :
    (left n P).eval (env p a z b) = onVector n P (unpack z).1 :=
  placed p a z b P _ (by unfold vars; omega) (by intro i; simp [unpack,base,splitPair])

theorem right_eval (p : Setup n) (a : ℝ) (z : Points n) (b : ℝ) (P : Term) :
    (right n P).eval (env p a z b) = onVector n P (unpack z).2 :=
  placed p a z b P _ (by unfold vars; omega) (by intro i; rfl)

theorem first_spec (n : ℕ) (P t : Term) :
    BoxSyntax.Spec n 0 0 (first n P) (first n t)
      (fun _ x _ => onVector n P x) (onVector n t) :=
  ⟨fun p a z b => first_eval p a z b _,fun p a z b => first_eval p a z b _⟩

theorem both_spec (n : ℕ) (P t : Term) :
    BoxSyntax.Spec (n+n) 0 1 (both n P t) (distance n)
      (fun p x _ => energy (onVector n P) (onVector n t) (level p) x) (pairedCost n) := by
  refine ⟨?_,fun p a z b => distance_eval p z a b⟩
  intro p a z b
  rw [both,pair,Term.eval,restrict_eval,restrict_eval,left_eval,left_eval,right_eval,right_eval]
  rfl

#print axioms first_spec
#print axioms both_spec
end Bridge.Workspace.SectionTerms
