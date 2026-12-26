import SolverBoundaryStationary

namespace FiniteDrawing.FiniteZero.Boundary.Syntax
open LeanCanny LeanCanny.ETR

def slot (k i : ℕ) := k + 1 + i

def extend {n : ℕ} (x : Fin n → ℝ) (y : ℝ) (i : Fin (n+1)) : ℝ :=
  if h : i.val < n then x ⟨i.val,h⟩ else y

def env {k n : ℕ} (p : Fin k → ℝ) (t : ℝ) (x : Fin n → ℝ) (y : ℝ) (j : ℕ) : ℝ :=
  if h : j < k then p ⟨j,h⟩ else if j = k then t else Formula.extend (extend x y) (j-(k+1))

def total (f : ℕ → Term) : ℕ → Term
  | 0 => .const 0
  | m+1 => .add (total f m) (f m)

def factor (d : ℕ) : Term := total (fun _ => .const 1) (2*d+2)
def contribution (k : ℕ) (f : Term) (i : ℕ) : Term :=
  .mul (.var (slot k i)) (Diff.term (slot k i) f)

def rhs (k n d : ℕ) (f : Term) (i : ℕ) : Term :=
  if i < n then .mul (.mul (.const (-1)) (.var k)) (Diff.term (slot k i) f)
  else .mul (.var k) (.add (.mul (factor d) f)
    (.mul (.const (-1)) (total (contribution k f) n)))

noncomputable def derivatives (k n : ℕ) (f : Term)
    (p : Fin k → ℝ) (x : Fin n → ℝ) (i : Fin n) :=
  (Diff.term (slot k i.val) f).eval (env p 0 x 0)

theorem total_eval (f : ℕ → Term) (n : ℕ) (v : ℕ → ℝ) :
    (total f n).eval v = ∑ j ∈ Finset.range n, (f j).eval v := by
  induction n with
  | zero => simp [total,Term.eval]
  | succ n ih => rw [total,Term.eval,ih,Finset.sum_range_succ]

theorem factor_eval (d : ℕ) (v : ℕ → ℝ) : (factor d).eval v = weight d := by
  rw [factor,total_eval]
  simp [weight,Term.eval]

variable {k n : ℕ} (p : Fin k → ℝ) (t : ℝ) (x : Fin n → ℝ) (y : ℝ)

@[simp] theorem env_low (i : Fin k) : env p t x y i.val = p i := by simp [env]
@[simp] theorem env_multiplier : env p t x y k = t := by simp [env]

theorem env_slot (i : Fin (n+1)) :
    env p t x y (slot k i.val) = extend x y i := by
  have a : ¬slot k i.val < k := by unfold slot; omega
  have b : slot k i.val ≠ k := by unfold slot; omega
  simp only [env,dite_eq_right a,ite_eq_right b,Formula.extend,
    show slot k i.val - (k+1) = i.val by unfold slot; omega,dite_eq_left i.isLt]

@[simp] theorem env_space (i : Fin n) : env p t x y (slot k i.val) = x i := by
  have h := env_slot p t x y i.castSucc
  simpa [extend] using h

@[simp] theorem env_last : env p t x y (slot k n) = y := by
  simpa [extend] using env_slot p t x y (Fin.last n)

theorem env_above (j : ℕ) (hj : slot k n < j) : env p t x y j = 0 := by
  unfold slot at hj
  simp [env,Formula.extend,show ¬j < k by omega,show j ≠ k by omega,
    show ¬j-(k+1) < n+1 by omega]

theorem env_axis (i : Fin n) (u : ℝ) :
    env p t (Slope.axis i x u) y = Slope.axis (slot k i.val) (env p t x y) u := by
  funext j
  by_cases h : j < k
  · have a : j ≠ slot k i.val := by unfold slot; omega
    simp [Slope.axis,env,h,a]
  by_cases e : j = k
  · subst j
    have a : k ≠ slot k i.val := by unfold slot; omega
    simp [Slope.axis,a]
  by_cases lt : j < slot k n
  · let l : Fin n := ⟨j-(k+1),by unfold slot at lt; omega⟩
    have jl : j = slot k l.val := by unfold slot; dsimp [l]; omega
    rw [jl,env_space]
    by_cases same : l = i
    · rw [same]
      simp [Slope.axis]
    have ne : slot k l.val ≠ slot k i.val := fun bad => same (Fin.ext (Nat.add_left_cancel bad))
    simp [Slope.axis,ne,same]
  have ne : j ≠ slot k i.val := by unfold slot at *; omega
  rcases (le_of_not_gt lt).eq_or_lt with eq|gt
  · subst j
    simp [Slope.axis,ne]
  · simp only [Slope.axis,ite_eq_right ne,env_above _ _ _ _ j gt]

variable {f : Term} {F : (Fin k → ℝ) → (Fin n → ℝ) → ℝ}
    (ok : ∀ p t x y, f.eval (env p t x y) = F p x)
include ok

theorem partials : Partials F (derivatives k n f) := by
  have a := syntax_partials f (fun p x => env p 0 x 0) (fun i : Fin n => slot k i.val)
    (fun p x i u => env_axis p 0 x 0 i u)
  simp only [ok] at a
  exact a

theorem derivative_eq (i : Fin n) :
    (Diff.term (slot k i.val) f).eval (env p t x y) = derivatives k n f p x i := by
  obtain ⟨q,cq,qe,sq⟩ := Diff.divided (slot k i.val) f (env p t x y)
  obtain ⟨r,cr,re,sr⟩ := partials ok p x i
  refine qe.symm.trans ((Diff.unique cq cr ?_).trans re)
  intro u
  apply add_left_cancel (a:=F p x)
  rw [← sr,← ok p t x y,← sq,← env_axis,ok]

theorem total_contribution :
    (total (contribution k f) n).eval (env p t x y) = ∑ i, x i * derivatives k n f p x i := by
  rw [total_eval,← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro i _
  rw [contribution,Term.eval,Term.eval,env_space,derivative_eq p t x y ok]

theorem rhs_system {d : ℕ} (sys : System F d (derivatives k n f) p t x y) (i : Fin (n+1)) :
    extend x y i ^ (2*d+1) = (rhs k n d f i.val).eval (env p t x y) := by
  by_cases h : i.val < n
  · let a : Fin n := ⟨i.val,h⟩
    rw [extend,dite_eq_left h,rhs,ite_eq_left h]
    change x a ^ (2*d+1) = (Term.mul _ (Diff.term (slot k a.val) f)).eval (env p t x y)
    rw [Term.eval,derivative_eq p t x y ok a,sys.2.1]
    simp [Term.eval]
  · rw [extend,dite_eq_right h,rhs,ite_eq_right h,Term.eval,Term.eval,env_multiplier,
      Term.eval,Term.eval,Term.eval,Term.eval,ok,factor_eval,total_contribution p t x y ok,sys.2.2]
    simp [sub_eq_add_neg]

#print axioms partials
#print axioms rhs_system

end FiniteDrawing.FiniteZero.Boundary.Syntax
