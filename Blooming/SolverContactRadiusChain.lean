import SolverContactRadiusRounded

namespace FiniteDrawing.FiniteZero.ContactRadius.Shell
open Complexity Bridge.GateInit Bridge.Workspace LeanCanny.ETR Set
open SectionTerms (locus onVector)
open BoxSyntax (square minus square_eval minus_eval square_space minus_space)
open Boundary.Syntax (total total_eval total_space)
open Bridge.Emit (ones)
noncomputable section

def link (d i : ℕ) :=
  square (minus (.var (d+i+1)) (square (.var (d+i))))

def chain (d k : ℕ) :=
  (square (minus (.var d) (.const 2))).add (total (link d) k)

theorem size_succ (k : ℕ) : size (k+1) = (size k)^2 := by
  unfold size
  rw [pow_succ (2:ℕ),pow_mul]

theorem chain_eq (d k : ℕ) (z : ℕ → ℝ) :
    (chain d k).eval z =
      (z d - 2)^2 + ∑ i ∈ Finset.range k, (z (d+i+1) - (z (d+i))^2)^2 := by
  rw [chain,Term.eval,square_eval,minus_eval,Term.eval,Term.eval,total_eval]
  simp [link,square_eval,minus_eval,Term.eval]

theorem chain_nonneg (d k : ℕ) (z : ℕ → ℝ) : 0 ≤ (chain d k).eval z := by
  rw [chain_eq]
  exact add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem chain_zero (d k : ℕ) (z : ℕ → ℝ) :
    (chain d k).eval z = 0 ↔ ∀ i ≤ k, z (d+i) = size i := by
  rw [chain_eq,add_eq_zero_iff_of_nonneg (sq_nonneg _)
    (Finset.sum_nonneg fun _ _ => sq_nonneg _),sq_eq_zero_iff,
    sub_eq_zero,Finset.sum_sq_eq_zero_iff]
  constructor
  · rintro ⟨start,step⟩ i hi
    induction i with
    | zero => simpa [size] using start
    | succ i ih =>
      rw [← Nat.add_assoc,sub_eq_zero.mp (step i (Finset.mem_range.mpr hi)),
        ih (by omega),size_succ]
  · intro all
    refine ⟨by simpa [size] using all 0 (Nat.zero_le _),fun i hi => ?_⟩
    have lt := Finset.mem_range.mp hi
    rw [Nat.add_assoc,all (i+1) lt,size_succ,all _ lt.le,sub_self]

variable {X : Type} {s : X → Word} {d k : X → ℕ}

theorem chain_space (hd : Space s (fun x => ones (d x)))
    (hk : Space s (fun x => ones (k x))) :
    Space s (fun x => (chain (d x) (k x)).toData.toBits) := by
  have two : Space s (fun _ => (Term.const 2).toData.toBits) :=
    Space.poly (const_poly _)
  have a := square_space (minus_space hd.variableTerm two)
  apply a.addTerm
  apply total_space (f:=fun x => link (d x)) hk
  intro Y u x i ctx hi
  have j := (hd.lift x ctx).unaryAdd hi
  exact square_space (minus_space j.unarySucc.variableTerm (square_space j.variableTerm))

#print axioms chain_zero
#print axioms chain_space
end
end FiniteDrawing.FiniteZero.ContactRadius.Shell
