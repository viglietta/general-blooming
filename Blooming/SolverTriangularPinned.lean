import SolverTriangularRealize
import SolverSectionCuts

namespace Bridge.Workspace.Triangular.BoxCut
open Bridge.GateInit Complexity LeanCanny.ETR FiniteDrawing.FiniteZero
open Boundary.Syntax (total total_eval total_space)
open BoxSyntax (square minus square_eval minus_eval square_space minus_space)
open SectionTerms (onVector locus)
open Bridge.Emit (ones)

def copyVar (n j : ℕ) : Term := if j < n then .var j else .const 0

def clean (n : ℕ) (P : Term) := replaceVars (copyVar n) P

def fixTerm (n j : ℕ) := square (minus (.var j) (.var (n+j)))

def pinned (n : ℕ) (P : Term) (i : ℕ) := (square (clean n P)).add (total (fixTerm n) i)

def projectTo {n i : ℕ} (le : i ≤ n) (x : Fin n → ℝ) (j : Fin i) := x ⟨j.val,j.isLt.trans_le le⟩

def face {n i : ℕ} (K : Set (Fin n → ℝ)) (le : i ≤ n) (z : Fin i → ℝ) :=
  {x | x ∈ K ∧ projectTo le x = z}

variable {n i : ℕ}

theorem clean_eval (P : Term) (z : Fin i → ℝ) (x : Fin n → ℝ) :
    (clean n P).eval (input z x) = onVector n P x := by
  rw [clean,replaceVars_eval,onVector]
  congr 1
  funext j
  by_cases h : j < n <;> simp [copyVar,h,Term.eval,Formula.extend,input]

theorem pin_eval (le : i ≤ n) (z : Fin i → ℝ) (x : Fin n → ℝ) (j : Fin i) :
    (fixTerm n j.val).eval (input z x) = (projectTo le x j - z j)^2 := by
  rw [fixTerm,square_eval,minus_eval,Term.eval,Term.eval]
  simp [projectTo,input,j.isLt.trans_le le,Formula.extend]

theorem pinned_domain (P : Term) (le : i ≤ n) (z : Fin i → ℝ) :
    domain n (pinned n P i) z = face (locus n P) le z := by
  ext x
  change run n (pinned n P i) z x = 0 ↔ onVector n P x = 0 ∧ projectTo le x = z
  rw [run,pinned,Term.eval,square_eval,clean_eval,total_eval,← Fin.sum_univ_eq_sum_range]
  simp only [pin_eval le z x]
  rw [add_eq_zero_iff_of_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _),
    Finset.sum_sq_eq_zero_iff]
  simp [sub_eq_zero,funext_iff]

theorem compact_face {K : Set (Fin n → ℝ)} (h : IsCompact K) (le : i ≤ n) (z : Fin i → ℝ) :
    IsCompact (face K le z) := by
  have cont : Continuous (projectTo le) := continuous_pi fun _ => continuous_apply _
  exact h.inter_right (isClosed_eq cont continuous_const)

theorem coordinate (i : Fin n) : onVector n (.var i.val) = fun x => x i := by
  funext x
  simp [onVector,Term.eval,Formula.extend]

theorem pinned_space {X : Type} {s : X → Word} {n i : X → ℕ} {P : X → Term}
    (hn : Space s (fun x => ones (n x))) (hp : Space s (fun x => (P x).toData.toBits))
    (hi : Space s (fun x => ones (i x))) :
    Space s (fun x => (pinned (n x) (P x) (i x)).toData.toBits) := by
  have base : Space s (fun x => (clean (n x) (P x)).toData.toBits) := by
    apply hp.replaceTerm (v:=fun x => copyVar (n x))
    intro Y t x j ctx hj
    have zero : Space t (fun _ => (Term.const 0).toData.toBits) := Space.poly (const_poly _)
    have bit := (Short.ofUnary hj).lt_bit (Short.ofUnary (hn.lift x ctx))
    apply (bit.cond hj.variableTerm zero).change
    intro y
    by_cases h : j y < n (x y) <;> simp [copyVar,h]
  have fixed : Space s (fun x => (total (fixTerm (n x)) (i x)).toData.toBits) := by
    apply total_space (f:=fun x => fixTerm (n x)) hi
    intro Y t x j ctx hj
    exact square_space (minus_space hj.variableTerm ((hn.lift x ctx).unaryAdd hj).variableTerm)
  exact (square_space base).addTerm fixed

#print axioms pinned_domain
#print axioms pinned_space
end Bridge.Workspace.Triangular.BoxCut
