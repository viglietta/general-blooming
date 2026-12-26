import SolverBoundarySyntax
import SolverBoxBoundary

namespace Bridge.Workspace.BoxSyntax
open LeanCanny.ETR FiniteDrawing.FiniteZero
open FiniteDrawing.FiniteZero.Boundary (feasible)
open FiniteDrawing.FiniteZero.Boundary.Syntax (env slot total total_eval env_low env_space)
open Extremum (box center)

abbrev params (k e : ℕ) := k+2+e
abbrev vars (k m : ℕ) := k+m+k+1
abbrev DataP (k e : ℕ) := Fin (params k e) → ℝ
abbrev Spatial (k m : ℕ) := Fin (vars k m) → ℝ

def base (k m : ℕ) (z : Spatial k m) (i : Fin k) := z ⟨i.val,by unfold vars; omega⟩
def aux (k m : ℕ) (z : Spatial k m) (i : Fin m) := z ⟨k+i.val,by unfold vars; omega⟩
def slack (k m : ℕ) (z : Spatial k m) (i : Fin k) := z ⟨k+m+i.val,by unfold vars; omega⟩
def last (k m : ℕ) (z : Spatial k m) := z ⟨k+m+k,by unfold vars; omega⟩

def pack {k m : ℕ} (x : Fin k → ℝ) (a : Fin m → ℝ) (u : Fin k → ℝ) (b : ℝ)
    (i : Fin (vars k m)) :=
  if low : i.val < k then x ⟨i.val,low⟩
  else if mid : i.val-k < m then a ⟨i.val-k,mid⟩
  else if hi : i.val-(k+m) < k then u ⟨i.val-(k+m),hi⟩ else b

section
variable {k m : ℕ} (x : Fin k → ℝ) (a : Fin m → ℝ) (u : Fin k → ℝ) (b : ℝ)
@[simp] theorem pack_base : base k m (pack x a u b) = x := by
  funext i
  simp [base,pack]

@[simp] theorem pack_aux : aux k m (pack x a u b) = a := by
  funext i
  simp [aux,pack]

@[simp] theorem pack_slack : slack k m (pack x a u b) = u := by
  funext i
  have low : ¬ k+m+i.val < k := by omega
  have mid : ¬ k+m+i.val-k < m := by omega
  simp only [slack,pack,dite_eq_right low,dite_eq_right mid,Nat.add_sub_cancel_left,
    dite_eq_left i.isLt]

@[simp] theorem pack_last : last k m (pack x a u b) = b := by
  have low : ¬ k+m+k < k := by omega
  have mid : ¬ k+m+k-k < m := by omega
  have hi : ¬ k+m+k-(k+m) < k := by omega
  simp only [last,pack,dite_eq_right low,dite_eq_right mid,dite_eq_right hi]
end

def square (f : Term) := f.mul f
def minus (f g : Term) := f.add ((Term.const (-1)).mul g)

def side (k m e i : ℕ) : Term :=
  let a := Term.var (slot (params k e) i)
  let s := Term.var (slot (params k e) (k+m+i))
  square (minus ((square (minus a (.var (i+1)))).add (square s)) (square (.var 0)))

def radius (k m e : ℕ) : Term :=
  square (minus (square (.var (slot (params k e) (k+m+k)))) (.var 0))

def lift (k m e : ℕ) (f h : Term) : Term :=
  ((square f).add (square (minus h (.var (k+1))))).add
    ((radius k m e).add (total (side k m e) k))

theorem square_eval (f : Term) (v : ℕ → ℝ) :
    (square f).eval v = (f.eval v)^2 := by rw [square,Term.eval,sq]

theorem minus_eval (f g : Term) (v : ℕ → ℝ) :
    (minus f g).eval v = f.eval v - g.eval v := by simp [minus,Term.eval,sub_eq_add_neg]

noncomputable section
def cost (k m e : ℕ) (f h : Term) (p : DataP k e) (z : Spatial k m) :=
  (lift k m e f h).eval (env p 0 z 0)

theorem cost_continuous (k m e : ℕ) (f h : Term) :
    Continuous (fun w : DataP k e × Spatial k m => cost k m e f h w.1 w.2) := by
  have c (j : ℕ) : Continuous (fun w : DataP k e × Spatial k m => env w.1 0 w.2 0 j) := by
    unfold env Formula.extend FiniteDrawing.FiniteZero.Boundary.Syntax.extend
    split_ifs <;> first | exact continuous_const | exact (continuous_apply _).comp continuous_snd |
      exact (continuous_apply _).comp continuous_fst
  exact (Boundary.Syntax.base_degree (lift k m e f h)).continuous.comp (continuous_pi c)

theorem cost_nonneg (k m e : ℕ) (f h : Term) (p : DataP k e) (z : Spatial k m) :
    0 ≤ cost k m e f h p z := by
  unfold cost lift
  rw [Term.eval,Term.eval,Term.eval,total_eval]
  apply add_nonneg
  · rw [square_eval,square_eval]
    exact add_nonneg (sq_nonneg _) (sq_nonneg _)
  · apply add_nonneg
    · rw [radius,square_eval]
      exact sq_nonneg _
    · apply Finset.sum_nonneg
      intro j _
      unfold side
      rw [square_eval]
      exact sq_nonneg _
end

end Bridge.Workspace.BoxSyntax
