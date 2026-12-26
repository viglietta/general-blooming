import SolverPolyProduct
import SolverMomentScale
import SolverTermValue

namespace FiniteDrawing.FiniteZero.Thom.Rational
open LeanCanny LeanCanny.ETR Finset Bridge.Workspace Complexity
noncomputable section

def Bounded (n : ℕ) (f : ℝ → ℝ) : Prop :=
  ∃ p : Poly, natDegree p ≤ n ∧ ∀ a, p.eval a = f a

namespace Bounded
variable {n m : ℕ} {f g : ℝ → ℝ}

theorem mono (h : Bounded n f) (le : n ≤ m) : Bounded m f := by
  obtain ⟨p,hp,e⟩ := h
  exact ⟨p,hp.trans le,e⟩

theorem const (a : ℝ) : Bounded 0 (fun _ => a) := by
  refine ⟨Polynomial.monomial 0 a,degree_le_iff.mpr ?_,fun x => ?_⟩
  · intro i hi
    simp only [Polynomial.coeff_monomial,Finsupp.single_apply,ite_eq_right (ne_of_gt hi)]
  · simp

theorem linear (a : ℝ) : Bounded 1 (fun x => x*a) := by
  refine ⟨Polynomial.monomial 1 a,degree_le_iff.mpr ?_,fun x => ?_⟩
  · intro i hi
    simp [ne_of_lt hi]
  · simp [Polynomial.eval_monomial,mul_comm]

theorem add (a : Bounded n f) (b : Bounded n g) :
    Bounded n (fun x => f x + g x) := by
  obtain ⟨p,hp,e⟩ := a
  obtain ⟨q,hq,v⟩ := b
  refine ⟨p+q,degree_le_iff.mpr ?_,fun x => ?_⟩
  · intro i hi
    change p.coeff i + q.coeff i = 0
    rw [degree_le_iff.mp hp i hi,degree_le_iff.mp hq i hi,zero_add]
  · rw [Polynomial.eval_add,e,v]

theorem mul (a : Bounded n f) (b : Bounded m g) :
    Bounded (n+m) (fun x => f x * g x) := by
  obtain ⟨p,hp,e⟩ := a
  obtain ⟨q,hq,v⟩ := b
  exact ⟨p*q,(degree_mul_le p q).trans (Nat.add_le_add hp hq),
    fun x => by rw [Polynomial.eval_mul,e,v]⟩

theorem pow (h : Bounded n f) (j : ℕ) : Bounded (j*n) (fun x => f x ^ j) := by
  induction j with
  | zero => simpa using const 1
  | succ j ih => simpa only [Nat.succ_mul,pow_succ] using ih.mul h

theorem sum {v : ℕ → ℝ → ℝ} (k : ℕ) (h : ∀ i, Bounded n (v i)) :
    Bounded n (fun x => ∑ i ∈ range k, v i x) := by
  induction k with
  | zero => simpa using (const 0).mono (Nat.zero_le n)
  | succ k ih => simpa only [sum_range_succ] using ih.add (h k)

theorem term {v : ℕ → ℝ → ℝ} (t : Term) (h : ∀ j, Bounded n (v j)) :
    Bounded (t.toData.size * n) (fun x => t.eval (fun j => v j x)) := by
  induction t with
  | const a => exact (const (a : ℝ)).mono (Nat.zero_le _)
  | var j =>
    have le : 1 ≤ (Term.var j).toData.size := by simp [Term.toData,Data.cons_size]; omega
    exact (h j).mono (by simpa only [one_mul] using Nat.mul_le_mul_right n le)
  | add u v hu hv =>
    have l : u.toData.size ≤ (u.add v).toData.size := by
      simp [Term.toData,Data.cons_size]; omega
    have r : v.toData.size ≤ (u.add v).toData.size := by
      simp [Term.toData,Data.cons_size]; omega
    exact (hu.mono (Nat.mul_le_mul_right _ l)).add (hv.mono (Nat.mul_le_mul_right _ r))
  | mul u v hu hv =>
    have le : u.toData.size + v.toData.size ≤ (u.mul v).toData.size := by
      simp [Term.toData,Data.cons_size]; omega
    exact (hu.mul hv).mono (by rw [← Nat.add_mul]; exact Nat.mul_le_mul_right _ le)

theorem interpolate (h : Bounded n f) {w : ℕ → ℕ → ℤ} (hw : Grid.Moments n w) (x : ℝ) :
    (∑ j ∈ range (n+1), (∑ u ∈ range (n+1), f u * (Grid.coeff n w j u : ℝ)) * x^j) =
    (Grid.scale n w : ℝ) * f x := by
  obtain ⟨p,hp,e⟩ := h
  have value_eq (a : ℝ) : f a = ∑ i ∈ range (n+1), p.coeff i * a^i :=
    (e a).symm.trans (eval_value hp a)
  rw [value_eq x,mul_sum]
  apply sum_congr rfl
  intro j hj
  rw [← mul_assoc]
  congr 1
  simp only [value_eq,sum_mul,mul_assoc]
  rw [sum_comm]
  calc
    _ = ∑ i ∈ range (n+1), p.coeff i * (if i = j then (Grid.scale n w : ℝ) else 0) := by
      apply sum_congr rfl
      intro i hi
      rw [← mul_sum,Grid.coeff_moment hw (Nat.le_of_lt_succ (mem_range.mp hj))
        (Nat.le_of_lt_succ (mem_range.mp hi))]
    _ = _ := by
      rw [sum_eq_single_of_mem j hj]
      · simp [mul_comm]
      · intro i _ ne
        simp [ne]

end Bounded

#print axioms Bounded.term
#print axioms Bounded.interpolate
end
end FiniteDrawing.FiniteZero.Thom.Rational
