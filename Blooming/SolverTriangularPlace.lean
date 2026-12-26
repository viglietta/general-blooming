import SolverTriangularSplit
import SolverSectionMachine

namespace Bridge.Workspace.Triangular.BoxCut
open Complexity LeanCanny.ETR FiniteDrawing.FiniteZero
open Boundary.Syntax (env slot env_low env_space)
open SectionTerms (onVector applyAt placed)
open Bridge.Emit (ones)

def input {k n : ℕ} (z : Fin k → ℝ) (x : Fin n → ℝ) (j : ℕ) :=
  if h : j < n then x ⟨j,h⟩ else Formula.extend z (j-n)

def run {k : ℕ} (n : ℕ) (P : Term) (z : Fin k → ℝ) (x : Fin n → ℝ) :=
  P.eval (input z x)

def tail {d : ℕ} (a k : ℕ) (p : Fin d → ℝ) (j : Fin k) := Formula.extend p (a+j.val)

def placeVar (n k d offset a j : ℕ) : Term :=
  if j < n then .var (slot d (offset+j))
  else if j-n < k then .var (a+(j-n)) else .const 0

def place (n k d offset a : ℕ) (P : Term) := replaceVars (placeVar n k d offset a) P

variable {n k d m offset a : ℕ}

theorem run_degree (n : ℕ) (P : Term) (z : Fin k → ℝ) :
    Degree P.toData.size (run n P z) := by
  apply Boundary.Syntax.substitute (Boundary.Syntax.base_degree P) (v:=input z)
  intro i
  by_cases h : i < n
  · simp only [input,dite_eq_left h]
    exact .coord _
  · simp only [input,dite_eq_right h]
    exact (Degree.const _).raise (by decide)

theorem place_eval (p : Fin d → ℝ) (t : ℝ) (w : Fin m → ℝ) (y : ℝ) (P : Term)
    (x : Fin n → ℝ) (dim : a+k ≤ d) (fit : offset+n ≤ m)
    (hx : ∀ i : Fin n, w ⟨offset+i.val,by omega⟩ = x i) :
    (place n k d offset a P).eval (env p t w y) = run n P (tail a k p) x := by
  rw [place,replaceVars_eval,run]
  congr 1
  funext i
  by_cases lo : i < n
  · rw [placeVar,ite_eq_left lo,Term.eval,env_space p t w y ⟨offset+i,by omega⟩]
    simpa [input,lo] using hx ⟨i,lo⟩
  by_cases hi : i-n < k
  · have lt : a+(i-n) < d := by omega
    rw [placeVar,ite_eq_right lo,ite_eq_left hi,Term.eval,env_low p t w y ⟨a+(i-n),lt⟩]
    simp [input,lo,hi,tail,Formula.extend,lt]
  · simp [placeVar,lo,hi,Term.eval,input,Formula.extend]

theorem tail_join (dim : a+k ≤ d) (p : Fin a → ℝ) (z : Fin k → ℝ) :
    tail a k (join d z p) = z := by
  funext i
  simp [tail,Formula.extend,join,show a+i.val < d by omega]

theorem join_low (dim : a ≤ d) (p : Fin a → ℝ) (z : Fin k → ℝ) (j : ℕ) (hj : j < a) :
    Formula.extend (join d z p) j = Formula.extend p j := by
  simp [Formula.extend,join,hj,hj.trans_le dim]

#print axioms place_eval
#print axioms run_degree
end Bridge.Workspace.Triangular.BoxCut
