import SolverContactRadiusWitnessTerms

namespace FiniteDrawing.FiniteZero.ContactRadius.Shell.Pair
open Complexity Bridge.Workspace LeanCanny.ETR Set
open SectionTerms (locus onVector)
open Layout (fst snd slacks early late root objective)
open BoxSyntax (square_eval)
noncomputable section

private theorem squares {m : ℕ} (a b c d e : ℝ) (f : Fin m → ℝ) :
    (a^2 + (b^2 + (c^2 + (d^2 + (e^2 + ∑ i, f i ^ 2)))) = 0) ↔
      a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 ∧ e = 0 ∧ ∀ i, f i = 0 := by
  have h := Finset.sum_nonneg (s:=Finset.univ) (f:=fun i => f i ^ 2) (fun _ _ => sq_nonneg _)
  have g := add_nonneg (sq_nonneg e) h
  have j := add_nonneg (sq_nonneg d) g
  have t := add_nonneg (sq_nonneg c) j
  rw [add_eq_zero_iff_of_nonneg (sq_nonneg a) (add_nonneg (sq_nonneg b) t),
    add_eq_zero_iff_of_nonneg (sq_nonneg b) t,
    add_eq_zero_iff_of_nonneg (sq_nonneg c) j,
    add_eq_zero_iff_of_nonneg (sq_nonneg d) g,
    add_eq_zero_iff_of_nonneg (sq_nonneg e) h,Finset.sum_sq_eq_zero_iff]
  simp

variable {m n k : ℕ} {P : Term}

def witnesses (n m k : ℕ) (P : Term) :=
  locus (Layout.dim (len n k) m) (equation n m k P)

theorem witnesses_iff (le : m ≤ n) (p : Data n m k) :
    p ∈ witnesses n m k P ↔ good le P k p := by
  change (equation n m k P).eval (Formula.extend p) = 0 ↔ _
  rw [equation,Term.eval,Term.eval,Term.eval,Term.eval,Term.eval,
    square_eval,square_eval,left_eval,right_eval,side_left,side_right,diff_eval,
    Term.eval,Term.eval,meter_eval,Term.eval,checks_eval p le]
  change (_ + (_ + (_ + (_ + ((_ * read n m k (twice k) p - (1:ℝ)) ^ 2 + _)))) = 0) ↔ _
  rw [squares]
  have convert (hx : fst (len n k) m p ∈ state n (outer k) P) :
      read n m k k p = size k ∧
      read n m k (thrice k) p = size (thrice k) ∧
      read n m k (twice k) p = size (twice k) :=
    ⟨read_eq p (by unfold outer thrice; omega) hx,read_eq p (by unfold outer; omega) hx,
      read_eq p (by unfold outer thrice; omega) hx⟩
  have nz : size (twice k) ≠ 0 := by unfold size; positivity
  constructor
  · rintro ⟨hx,hy,a,b,c,t⟩
    obtain ⟨r,s,l⟩ := convert hx
    rw [r,sub_eq_zero] at a
    rw [s,sub_eq_zero] at b
    rw [l,sub_eq_zero] at c
    refine ⟨hx,hy,a,b,?_,fun i => sub_eq_zero.mp (t i)⟩
    exact mul_right_cancel₀ nz (c.trans (inv_mul_cancel₀ nz).symm)
  · rintro ⟨hx,hy,a,b,c,t⟩
    obtain ⟨r,s,l⟩ := convert hx
    refine ⟨hx,hy,?_,?_,?_,fun i => sub_eq_zero.mpr (t i)⟩
    · rw [r,a,sub_self]
    · rw [s,b,sub_self]
    · rw [l,c,inv_mul_cancel₀ nz,sub_self]

#print axioms witnesses_iff
end
end FiniteDrawing.FiniteZero.ContactRadius.Shell.Pair
