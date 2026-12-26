import SolverBoxSyntaxDefs
import SolverSweepPaired

namespace Bridge.Workspace.SectionTerms
open Complexity LeanCanny.ETR FiniteDrawing.FiniteZero FiniteDrawing.FiniteZero.Sweep
open Boundary.Syntax (env slot total total_eval env_low env_space)
open BoxSyntax (square minus square_eval minus_eval params vars DataP Spatial base)
open Emit (ones)

def delta (n i : ℕ) :=
  square (minus (.var (slot (params (n+n) 1) i))
    (.var (slot (params (n+n) 1) (n+i))))

def distance (n : ℕ) := total (delta n) n

def restrict (n : ℕ) (P t : Term) :=
  (square P).add (square (minus t (.var (n+n+2))))

def pair (n : ℕ) (P t Q u : Term) := (restrict n P t).add (restrict n Q u)

variable {n : ℕ}
abbrev Setup (n : ℕ) := DataP (n+n) 1
abbrev Points (n : ℕ) := Spatial (n+n) 0
def unpack (z : Points n) := splitPair n (base (n+n) 0 z)
def level (p : Setup n) := p ⟨n+n+2,by unfold params; omega⟩

theorem distance_eval (p : Setup n) (z : Points n) (a b : ℝ) :
    (distance n).eval (env p a z b) = pairedCost n (base (n+n) 0 z) := by
  rw [distance,total_eval,← Fin.sum_univ_eq_sum_range,pairedCost,cost]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h (j : Fin (vars (n+n) 0)) :
      (Term.var (slot (params (n+n) 1) j.val)).eval (env p a z b) = z j := by
    rw [Term.eval,env_space]
  rw [delta,square_eval,minus_eval,h ⟨i.val,by unfold vars; omega⟩,
    h ⟨n+i.val,by unfold vars; omega⟩]
  rfl

theorem restrict_eval (p : Setup n) (z : Points n) (a b : ℝ) (P t : Term) :
    (restrict n P t).eval (env p a z b) = (P.eval (env p a z b))^2 +
      (t.eval (env p a z b) - level p)^2 := by
  rw [restrict,Term.eval,square_eval,square_eval,minus_eval,Term.eval]
  rw [env_low p a z b ⟨n+n+2,by unfold params; omega⟩]
  rfl

def energy (P t : (Fin n → ℝ) → ℝ) (v : ℝ) (z : Fin (n+n) → ℝ) :=
  let x := (splitPair n z).1
  let y := (splitPair n z).2
  (P x^2 + (t x - v)^2) + (P y^2 + (t y - v)^2)

theorem energy_zero (P t : (Fin n → ℝ) → ℝ) (v : ℝ) (z : Fin (n+n) → ℝ) :
    energy P t v z = 0 ↔ z ∈ pairSet {x | P x = 0} t v := by
  have blocks (a b : ℝ) : 0 ≤ a^2+b^2 := add_nonneg (sq_nonneg _) (sq_nonneg _)
  have both (a b : ℝ) : a^2+b^2 = 0 ↔ a = 0 ∧ b = 0 := by
    rw [add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)]
    simp
  unfold energy
  dsimp only
  rw [add_eq_zero_iff_of_nonneg (blocks _ _) (blocks _ _),both,both,sub_eq_zero,sub_eq_zero]
  rfl

#print axioms distance_eval
#print axioms energy_zero
end Bridge.Workspace.SectionTerms
