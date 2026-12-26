import SolverLift
import CompileLengthWord
import CompilePolynomial

namespace FiniteDrawing.Signs
open LeanCanny LeanCanny.ETR LeanCanny.ETR.Codec LeanCanny.Connectivity
open Complexity SaddleShell

private theorem empty_size : (Data.l []).size = 2 := Data.size_empty
private theorem unary_size (j : ℕ) : (unary j).size = 2*j + 2 := by
  unfold unary
  induction j with
  | zero => exact empty_size
  | succ j ih =>
    rw [List.replicate_succ,Data.cons_size,empty_size,ih]
    omega

private theorem term_min (p : Term) : 8 ≤ p.toData.size := by
  cases p with
  | const z =>
    cases z <;> simp only [Term.toData,integer,Data.cons_size,empty_size,unary_size] <;> omega
  | _ => simp only [Term.toData,Data.cons_size,empty_size,unary_size]; omega

def weight (l : List Term) := (l.map (fun p => p.toData.size)).sum

theorem test_cost (f : Formula) :
    8 * (tests f).length ≤ weight (tests f) ∧
    weight (tests f) + 6 * (tests f).length ≤ f.toData.size ∧ 4 ≤ f.toData.size := by
  induction f with
  | eqZero p | ltZero p =>
    have := term_min p
    simp only [weight,tests,Formula.toData,Data.cons_size,empty_size,unary_size,List.map_cons,
      List.map_nil,List.length_cons,List.length_nil,List.sum_cons,List.sum_nil]
    omega
  | _ =>
    simp only [weight,tests,Formula.toData,Data.cons_size,empty_size,unary_size,List.map_append,
      List.length_append,List.sum_append,List.length_nil,List.map_nil,List.sum_nil] at *
    omega

theorem count_bound (f : Formula) : (tests f).length ≤ f.toData.size := by
  have := test_cost f
  omega

theorem residual_size (p u : Term) :
    (residual p u).toData.size = 4*p.toData.size + 4*u.toData.size + 108 := by
  have neg : (integer (-1)).size = 8 := by
    change (integer (Int.negSucc 0)).size = 8
    simp [integer,natural,Data.cons_size,unary_size]
  simp only [residual,Term.toData,Data.cons_size,empty_size,unary_size,neg]
  omega

theorem equation_size (n : ℕ) (l : List Term) :
    (equation n l).toData.size =
      4 * weight l + 8 * n * l.length + 4 * l.length^2 + 144 * l.length + 10 := by
  induction l generalizing n with
  | nil =>
    simp only [equation,weight,List.map_nil,List.sum_nil,List.length_nil]
    rw [Nat.mul_zero]
    change (Term.const (Int.ofNat 0)).toData.size = 10
    simp [Term.toData,integer,natural,Data.cons_size,unary_size]
  | cons p l ih =>
    rw [equation,Term.toData,Data.cons_size,Data.cons_size,Data.cons_size,empty_size,
      residual_size,ih]
    simp only [Term.toData,Data.cons_size,empty_size,unary_size,weight,List.map_cons,List.sum_cons,
      List.length_cons]
    ring

private theorem square_cost (n s m w : ℕ)
    (h : 8*m ≤ w) (k : w + 6*m ≤ s) (u : 4 ≤ s) (z : m = 0 → w = 0) :
    4*w + 8*n*m + 4*m^2 + 144*m + 10 ≤ (n+s+1)^2 := by
  by_cases hm : m = 0
  · rw [z hm,hm]
    have a : 5 ≤ n+s+1 := by omega
    exact (show 4*0 + 8*n*0 + 4*0^2 + 144*0 + 10 ≤ 5^2 by simp).trans
      (Nat.pow_le_pow_left a 2)
  have b : 14*m ≤ s := by omega
  have c : 14 ≤ s := by omega
  have d : 1 ≤ m := by omega
  nlinarith only [k,b,d,Nat.mul_le_mul b b,Nat.mul_le_mul_right s c,
    Nat.mul_le_mul_left m d,Nat.mul_le_mul_left n b,Nat.zero_le n,Nat.zero_le (n*n)]

theorem size_bound (n : ℕ) (f : Formula) :
    (equation n (tests f)).toData.size ≤ (n + f.toData.size + 1)^2 := by
  obtain ⟨a,b,c⟩ := test_cost f
  rw [equation_size]
  apply square_cost _ _ _ _ a b c
  intro h
  rw [List.length_eq_zero_iff.mp h]
  rfl

theorem size_bound_point (q : PointQuery) :
    (equation q.space.dimension (tests q.space.formula)).toData.size ≤
      (Input.point q).encode.length^2 := by
  apply (size_bound _ _).trans
  apply Nat.pow_le_pow_left
  simp only [Input.encode,Input.toData,Data.length_toBits,Data.cons_size,unary_size,empty_size]
  omega

open Compile
theorem size_bound_word (x : Binary.File) (r : ContactPolicy) (s : Bool) :
    let d := (pointQuery x r s).space
    (equation d.dimension (tests d.formula)).toData.size ≤
      (compile r s (Binary.code x)).length^2 := by
  rw [compile,FreeNet.Physical.Drawing.round_trip]
  exact size_bound_point _

theorem size_polynomial (r : ContactPolicy) (s : Bool) :
    ∃ b, PolynomialBound b ∧ ∀ x : Binary.File, let d := (pointQuery x r s).space
      (equation d.dimension (tests d.formula)).toData.size ≤ b (Binary.code x).length := by
  obtain ⟨p,hp,v⟩ := polynomial_length r s
  exact ⟨_,hp.pow 2,fun x => (size_bound_word x r s).trans (Nat.pow_le_pow_left (v _) 2)⟩

#print axioms size_bound_word
#print axioms size_polynomial
#print axioms count_bound
#print axioms equation_size
#print axioms size_bound
end FiniteDrawing.Signs
