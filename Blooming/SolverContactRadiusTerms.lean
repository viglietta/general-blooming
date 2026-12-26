import SolverContactRadiusLayout
import SolverSectionBoundary

namespace FiniteDrawing.FiniteZero.ContactRadius.Layout
open Bridge.Workspace LeanCanny.ETR Set
open Boundary.Syntax (env slot total total_eval env_low env_space)
open BoxSyntax (square minus square_eval minus_eval params vars DataP Spatial base)
open SectionTerms (onVector locus applyAt placed)
noncomputable section

variable {n m : ℕ}

def side (n m : ℕ) (z : Input n m) (i : Fin m) :=
  objective n m z - ((z ⟨i.val,by unfold dim; omega⟩ -
    z ⟨n+i.val,by unfold dim; omega⟩)^2 + (slacks n m z i)^2)

def part (x h e r : ℝ) := x^2+(h+e^2-r)^2

def energy (n m : ℕ) (P Q H J : Term) (t u : ℝ) (z : Input n m) :=
  part (onVector n P (fst n m z)) (onVector n H (fst n m z)) (early n m z) t +
    (part (onVector n Q (snd n m z)) (onVector n J (snd n m z)) (late n m z) u +
      ∑ i, (side n m z i)^2)

theorem part_nonneg (x h e r : ℝ) : 0 ≤ part x h e r :=
  add_nonneg (sq_nonneg _) (sq_nonneg _)

theorem part_zero (x h e r : ℝ) : part x h e r = 0 ↔ x = 0 ∧ h+e^2 = r := by
  rw [part,add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)]
  simp [sub_eq_zero]

theorem points_iff (le : m ≤ n) (P Q H J : Term) (t u : ℝ) (z : Input n m) :
    z ∈ points le (locus n P) (locus n Q) (onVector n H) (onVector n J) t u ↔
      energy n m P Q H J t u z = 0 := by
  have fl : 0 ≤ ∑ i, (side n m z i)^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [energy,add_eq_zero_iff_of_nonneg (part_nonneg _ _ _ _)
    (add_nonneg (part_nonneg _ _ _ _) fl),add_eq_zero_iff_of_nonneg (part_nonneg _ _ _ _) fl,
    part_zero,part_zero,Finset.sum_sq_eq_zero_iff]
  simp [points,locus,side,sub_eq_zero,project,fst,snd]

def slotAt (n m i : ℕ) := Term.var (slot (params (dim n m) 2) i)
def objectiveTerm (n m : ℕ) := square (slotAt n m (n+n+m))
def sideTerm (n m i : ℕ) :=
  square (minus (objectiveTerm n m)
    ((square (minus (slotAt n m i) (slotAt n m (n+i)))).add
      (square (slotAt n m (n+n+i)))))

def partTerm (P H e r : Term) :=
  (square P).add (square (minus (H.add (square e)) r))

def atX (n m : ℕ) := applyAt n (params (dim n m) 2) 0
def atY (n m : ℕ) := applyAt n (params (dim n m) 2) n
def polynomial (n m : ℕ) (P Q H J : Term) :=
  (partTerm (atX n m P) (atX n m H) (slotAt n m (n+n+m+1)) (.var (dim n m+2))).add
    ((partTerm (atY n m Q) (atY n m J) (slotAt n m (n+n+m+2)) (.var (dim n m+3))).add
      (total (sideTerm n m) m))

theorem partTerm_eval (P H e r : Term) (z : ℕ → ℝ) :
    (partTerm P H e r).eval z = part (P.eval z) (H.eval z) (e.eval z) (r.eval z) := by
  rw [partTerm,Term.eval,square_eval,square_eval,minus_eval,Term.eval,square_eval,part]

abbrev Setup (n m : ℕ) := DataP (dim n m) 2
abbrev Pts (n m : ℕ) := Spatial (dim n m) 0

variable (p : Setup n m) (a : ℝ) (z : Pts n m) (b : ℝ)

theorem slotAt_eval (i : ℕ) (le : i < dim n m) :
    (slotAt n m i).eval (env p a z b) = base (dim n m) 0 z ⟨i,le⟩ := by
  rw [slotAt,Term.eval,env_space p a z b ⟨i,by unfold vars; omega⟩]
  rfl

theorem objective_eval :
    (objectiveTerm n m).eval (env p a z b) = objective n m (base (dim n m) 0 z) := by
  rw [objectiveTerm,square_eval,slotAt_eval p a z b _ (by unfold dim; omega)]
  rfl

theorem side_eval :
    (total (sideTerm n m) m).eval (env p a z b) =
      ∑ i, (side n m (base (dim n m) 0 z) i)^2 := by
  rw [total_eval,← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [sideTerm,square_eval,minus_eval,objective_eval,Term.eval,square_eval,square_eval,
    minus_eval,slotAt_eval p a z b i.val (by unfold dim; omega),
    slotAt_eval p a z b (n+i.val) (by unfold dim; omega),
    slotAt_eval p a z b (n+n+i.val) (by unfold dim; omega)]
  rfl

theorem atX_eval (P : Term) :
    (atX n m P).eval (env p a z b) = onVector n P (fst n m (base (dim n m) 0 z)) :=
  placed p a z b P _ (by unfold dim vars; omega) (by intro i; simp [fst,base])

theorem atY_eval (P : Term) :
    (atY n m P).eval (env p a z b) = onVector n P (snd n m (base (dim n m) 0 z)) :=
  placed p a z b P _ (by unfold dim vars; omega) (by intro i; rfl)

theorem polynomial_eval (P Q H J : Term) :
    (polynomial n m P Q H J).eval (env p a z b) = energy n m P Q H J
      (p ⟨dim n m+2,by unfold params; omega⟩) (p ⟨dim n m+3,by unfold params; omega⟩)
      (base (dim n m) 0 z) := by
  rw [polynomial,Term.eval,Term.eval,partTerm_eval,partTerm_eval,side_eval]
  rw [atX_eval,atX_eval,atY_eval,atY_eval]
  rw [slotAt_eval p a z b (n+n+m+1) (by unfold dim; omega),
    slotAt_eval p a z b (n+n+m+2) (by unfold dim; omega)]
  rw [Term.eval,Term.eval,env_low p a z b ⟨dim n m+2,by unfold params; omega⟩,
    env_low p a z b ⟨dim n m+3,by unfold params; omega⟩]
  rfl

#print axioms points_iff
#print axioms polynomial_eval
end
end FiniteDrawing.FiniteZero.ContactRadius.Layout
