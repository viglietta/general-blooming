import SolverGridSample

namespace Bridge.Workspace.Jet
open LeanCanny.ETR FiniteDrawing.Signs FiniteDrawing.FiniteZero
open FiniteDrawing.FiniteZero.Reciprocal Finset

def add (x y : ℤ × ℤ) : ℤ × ℤ := (x.1+y.1,x.2+y.2)
def mul (x y : ℤ × ℤ) : ℤ × ℤ := (x.1*y.1,x.2*y.1+x.1*y.2)

def eval (z : ℕ → ℤ) (i : ℕ) : Term → ℤ × ℤ
  | .const a => (a,0)
  | .var j => (z j,if j = i then 1 else 0)
  | .add p q => add (eval z i p) (eval z i q)
  | .mul p q => mul (eval z i p) (eval z i q)

def coordinate (k D u j : ℕ) : ℤ := if j < k then (Rewrite.digits D u j : ℤ) else 0

def sample (n : ℕ) (f : Formula) (i u : ℕ) : ℤ :=
  -(∑ t ∈ range (tests f).length,
    (eval (coordinate (n+(tests f).length) (2*limit f) u) i
      (residual ((tests f)[t]?.getD (.const 0)) (.var (n+t)))).2)

theorem eval_cast (z : ℕ → ℤ) (i : ℕ) (p : Term) :
    ((eval z i p).1 : ℝ) = p.eval (fun j => (z j : ℝ)) ∧
    ((eval z i p).2 : ℝ) = (Diff.term i p).eval (fun j => (z j : ℝ)) := by
  induction p with
  | const a => simp [eval,Diff.term,Term.eval]
  | var j => simp [eval,Diff.term,Term.eval]
  | add p q a b =>
    simp only [eval,add,Diff.term,Term.eval,Int.cast_add,a.1,a.2,b.1,b.2,and_self]
  | mul p q a b =>
    simp only [eval,mul,Diff.term,Term.eval,Int.cast_add,Int.cast_mul,a.1,a.2,b.1,b.2,and_self]

theorem equation_sum (n : ℕ) (l : List Term) (z : ℕ → ℤ) (i : ℕ) :
    (eval z i (equation n l)).2 =
      ∑ t ∈ range l.length,
        (eval z i (residual (l[t]?.getD (.const 0)) (.var (n+t)))).2 := by
  induction l generalizing n with
  | nil => simp [equation,eval]
  | cons p l ih =>
    rw [equation,eval,add,List.length_cons,sum_range_succ']
    simp only [ih (n+1),List.getElem?_cons_zero,List.getElem?_cons_succ,
      Option.getD_some,Nat.add_zero]
    rw [Int.add_comm]
    congr 1
    apply sum_congr rfl
    intro t _
    rw [show n+1+t = n+(t+1) by omega]

theorem negative_sum (n : ℕ) (f : Formula) (i : Index n f) (z : ℕ → ℤ)
    (y : Index n f → ℝ) (h : (fun j => (z j : ℝ)) = env n f (unpack n f y)) :
    negative n f i y =
      ((-(∑ t ∈ range (tests f).length,
        (eval z (slot n f i) (residual ((tests f)[t]?.getD (.const 0)) (.var (n+t)))).2) : ℤ) : ℝ) := by
  rw [← equation_sum,Int.cast_neg,(eval_cast _ _ _).2,h]
  rfl

theorem coordinate_env (n : ℕ) (f : Formula) (D u : ℕ) :
    (fun j => (coordinate (n+(tests f).length) D u j : ℝ)) =
      env n f (unpack n f (Grid.point (slot n f) D u)) := by
  funext j
  by_cases h : j < n+(tests f).length
  · obtain ⟨i,rfl⟩ := slot_hit n f h
    rw [env_slot]
    simp [coordinate,h,Grid.point]
  · rw [env_unused n f _ (Nat.le_of_not_lt h)]
    simp [coordinate,h]

theorem gridValues (n : ℕ) (f : Formula) : GridValues n f (sample n f) := by
  intro i u
  exact (negative_sum n f i _ _ (coordinate_env n f _ u)).symm

#print axioms negative_sum
#print axioms gridValues
#print axioms eval_cast
#print axioms equation_sum
end Bridge.Workspace.Jet
