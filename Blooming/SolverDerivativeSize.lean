import SolverDerivative

namespace FiniteDrawing.FiniteZero.Diff
open LeanCanny LeanCanny.ETR LeanCanny.ETR.Codec LeanCanny.Connectivity
open Signs

private theorem unary_size (j : ℕ) : (unary j).size = 2*j + 2 := by
  unfold unary
  induction j with
  | zero => exact Data.size_empty
  | succ j ih =>
    rw [List.replicate_succ,Data.cons_size,Data.size_empty,ih]
    omega

private theorem zero_size : (Term.const 0).toData.size = 10 := by
  change (Term.const (Int.ofNat 0)).toData.size = 10
  simp [Term.toData,integer,natural,Data.cons_size,unary_size]

private theorem one_size : (Term.const 1).toData.size = 14 := by
  change (Term.const (Int.ofNat 1)).toData.size = 14
  simp [Term.toData,integer,natural,Data.cons_size,unary_size,bit]

private theorem add_size (p q : Term) :
    (Term.add p q).toData.size = p.toData.size + q.toData.size + 8 := by
  simp only [Term.toData,Data.cons_size,Data.size_empty,unary_size]
  omega

private theorem mul_size (p q : Term) :
    (Term.mul p q).toData.size = p.toData.size + q.toData.size + 10 := by
  simp only [Term.toData,Data.cons_size,Data.size_empty,unary_size]
  omega

private theorem var_size (j : ℕ) : (Term.var j).toData.size = 2*j + 8 := by
  simp only [Term.toData,Data.cons_size,Data.size_empty,unary_size]
  omega

theorem term_var_size (i j : ℕ) : (term i (.var j)).toData.size ≤ 14 := by
  by_cases e : j = i <;> simp [term,e,zero_size,one_size]

theorem term_size (i : ℕ) (p : Term) : (term i p).toData.size ≤ p.toData.size^2 := by
  induction p with
  | const a =>
    rw [term,zero_size]
    apply (show 10 ≤ 8^2 by decide).trans
    apply Nat.pow_le_pow_left
    cases a <;> simp only [Term.toData,integer,Data.cons_size,Data.size_empty,unary_size] <;> omega
  | var j =>
    apply (term_var_size _ _).trans
    apply (show 14 ≤ 8^2 by decide).trans
    apply Nat.pow_le_pow_left
    rw [var_size]
    omega
  | add p q hp hq | mul p q hp hq =>
    simp only [term,add_size,mul_size]
    nlinarith only [hp,hq,Nat.zero_le p.toData.size,Nat.zero_le q.toData.size,
      Nat.zero_le (p.toData.size*q.toData.size)]

theorem term_residual_size (i : ℕ) (p u : Term) :
    (term i (residual p u)).toData.size =
      4*((term i p).toData.size + (term i u).toData.size) +
      10*(p.toData.size + u.toData.size) + 370 := by
  have neg : (Term.const (-1)).toData.size = 12 := by
    change (Term.const (Int.negSucc 0)).toData.size = 12
    simp [Term.toData,integer,natural,Data.cons_size,unary_size]
  simp only [Signs.residual,term,add_size,mul_size,zero_size,neg]
  omega

theorem term_equation_size (i n : ℕ) (l : List Term) :
    (term i (equation n l)).toData.size ≤ 4*(weight l)^2 + 10*weight l +
      20*n*l.length + 10*l.length^2 + 504*l.length + 10 := by
  induction l generalizing n with
  | nil => simp [equation,term,zero_size,weight]
  | cons p l ih =>
    have cost : weight (p :: l) = p.toData.size + weight l := by simp [weight]
    rw [equation,term,add_size,term_residual_size,var_size,cost,List.length_cons]
    nlinarith only [term_var_size i n,term_size i p,ih (n+1),Nat.zero_le (p.toData.size*weight l)]

private theorem square_cost (n s m w : ℕ)
    (a : 8*m ≤ w) (b : w + 6*m ≤ s) (c : 4 ≤ s) (z : m = 0 → w = 0) :
    4*w^2 + 10*w + 20*n*m + 10*m^2 + 504*m + 10 ≤ 4*(n+s+1)^2 := by
  by_cases hm : m = 0
  · rw [z hm,hm]
    have hs : 5 ≤ n+s+1 := by omega
    simpa using (show 10 ≤ 4*5^2 by decide).trans
      (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left hs 2))
  have d : 1 ≤ m := by omega
  have e : n + (w + 6*m) + 1 ≤ n+s+1 := by omega
  apply le_trans _ (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left e 2))
  nlinarith only [d,Nat.mul_le_mul_left m d,Nat.mul_le_mul_left w d,
    Nat.mul_le_mul_left m a,Nat.zero_le (n*w),Nat.zero_le (n*m),Nat.zero_le n,
    Nat.zero_le (n*n)]

theorem term_equation_bound (i n : ℕ) (f : Formula) :
    (term i (equation n (tests f))).toData.size ≤ 4*(n+f.toData.size+1)^2 := by
  obtain ⟨a,b,c⟩ := test_cost f
  refine (term_equation_size _ _ _).trans (square_cost _ _ _ _ a b c ?_)
  intro h
  rw [List.length_eq_zero_iff.mp h]
  rfl

def gradient (k : ℕ) (p : Term) : LeanCanny.Data :=
  Data.l ((List.range k).map fun i => (term i p).toData)

theorem gradient_bound (k : ℕ) (p : Term) {b : ℕ}
    (h : ∀ i, (term i p).toData.size ≤ b) :
    (gradient k p).toBits.length ≤ k*b+2 := by
  have aux (l : List ℕ) :
      (Data.l (l.map fun i => (term i p).toData)).size ≤ l.length*b+2 := by
    induction l with
    | nil => simp
    | cons i l ih =>
      rw [List.map_cons,Data.cons_size,List.length_cons,Nat.succ_mul]
      have := h i
      omega
  rw [Data.length_toBits]
  simpa only [gradient,List.length_range] using aux (List.range k)

theorem gradient_size (k : ℕ) (p : Term) :
    (gradient k p).toBits.length ≤ k*p.toData.size^2 + 2 :=
  gradient_bound _ _ (fun i => term_size i p)

def system (n : ℕ) (f : Formula) : LeanCanny.Data :=
  gradient (n + (tests f).length) (equation n (tests f))

theorem system_size (n : ℕ) (f : Formula) :
    (system n f).toBits.length ≤ (n+(tests f).length)*(4*(n+f.toData.size+1)^2)+2 :=
  gradient_bound _ _ (fun i => term_equation_bound i n f)

theorem system_point (q : PointQuery) :
    (system q.space.dimension q.space.formula).toBits.length ≤
      2*(Input.point q).encode.length^3 + 2 := by
  apply (system_size _ _).trans
  have a := Reciprocal.point_budget q
  simp only [Reciprocal.Index,Fintype.card_sum,Fintype.card_fin] at a
  have b : 2*(q.space.dimension + (tests q.space.formula).length) ≤
      (Input.point q).encode.length := by omega
  have c : q.space.dimension + q.space.formula.toData.size + 1 ≤
      (Input.point q).encode.length := by
    simp only [Input.encode,Input.toData,Data.length_toBits,Data.cons_size,unary_size,Data.size_empty]
    omega
  apply Nat.add_le_add_right
  convert Nat.mul_le_mul_left 2 (Nat.mul_le_mul b (Nat.pow_le_pow_left c 2)) using 1 <;> ring

open Compile Complexity SaddleShell

theorem system_word (x : Binary.File) (r : ContactPolicy) (s : Bool) :
    let d := (pointQuery x r s).space
    (system d.dimension d.formula).toBits.length ≤
      2*(compile r s (Binary.code x)).length^3 + 2 := by
  rw [compile,FreeNet.Physical.Drawing.round_trip]
  exact system_point _

theorem system_polynomial (r : ContactPolicy) (s : Bool) :
    ∃ b, PolynomialBound b ∧ ∀ x : Binary.File, let d := (pointQuery x r s).space
      (system d.dimension d.formula).toBits.length ≤ b (Binary.code x).length := by
  obtain ⟨p,hp,v⟩ := polynomial_length r s
  have c := PolynomialBound.constant 2
  exact ⟨_,(c.mul (hp.pow 3)).add c,fun x => (system_word x r s).trans
    (Nat.add_le_add_right (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left (v _) 3)) 2)⟩

#print axioms term_size
#print axioms term_equation_bound
#print axioms gradient_size
#print axioms system_word
#print axioms system_polynomial
end FiniteDrawing.FiniteZero.Diff
