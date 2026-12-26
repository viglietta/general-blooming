import SolverTriangularBox
import SolverTriangularMenu
import SolverTriangularSymbolic

namespace Bridge.Workspace.Triangular.BoxCut
open Finset Rewrite FiniteDrawing.FiniteZero LeanCanny.ETR
noncomputable section

def atLine (i a M : ℕ) (c : Polar.Table) (A B u : ℕ) (z : Fin i → ℝ) (t : ℝ) :=
  Thom.value M (lineAt a M (sectionAt (a+1) M c A B z) u) t

def atGrid (i a M : ℕ) (c : Polar.Table) (A B u H g : ℕ) : ℤ :=
  ∑ j ∈ range (M+1), (∑ v ∈ range ((M+1)^i),
    c (A*(M+1)^(a+1+i)+(v*(M+1)^(a+1)+(j*(M+1)^a+u))) B *
      ∏ l ∈ range i, (digits H g l : ℤ) ^ digits M v l) * (digits H g i : ℤ)^j

theorem atGrid_eq (i a M : ℕ) (c : Polar.Table) (A B u H g : ℕ) :
    atLine i a M c A B u (fun l => (digits H g l.val : ℝ)) (digits H g i : ℝ) =
      (atGrid i a M c A B u H g : ℝ) := by
  simp only [atLine,Thom.value,lineAt,sectionAt,atGrid,Int.cast_sum,Int.cast_mul,
    Int.cast_prod,Int.cast_pow,Int.cast_natCast]
  refine sum_congr rfl fun j _ => congrArg (· * (digits H g i : ℝ)^j) ?_
  refine sum_congr rfl fun v _ => congrArg (_ * ·) ?_
  exact prod_congr rfl fun l hl => by simp [Formula.extend,mem_range.mp hl]

theorem reindex {i k d : ℕ} {f : (Fin i → ℝ) → ℝ} (h : Degree d f)
    (p : Fin i → Fin k) : Degree d (fun z : Fin k → ℝ => f (fun l => z (p l))) := by
  induction h with
  | const => exact .const _
  | coord j => exact .coord _
  | add _ _ a b => exact a.add b
  | mul _ _ a b => exact a.mul b
  | raise _ le a => exact a.raise le

theorem section_degree (i a M : ℕ) (c : Polar.Table) (A B u : ℕ) :
    Degree (i*M) (fun z : Fin i → ℝ => sectionAt a M c A B z u) := by
  apply Box.sum (fun v z => (c (A*(M+1)^(a+i)+(v*(M+1)^a+u)) B : ℝ) *
    Polar.mon i (Formula.extend z) (digits M v)) _ (range ((M+1)^i))
  intro v
  have eq : @Formula.extend i = @Symbolic.extend i := rfl
  rw [eq]
  simpa only [Nat.zero_add] using
    (Degree.const (c (A*(M+1)^(a+i)+(v*(M+1)^a+u)) B : ℝ)).mul (Symbolic.digit_degree i M v)

theorem line_degree (i a M : ℕ) (c : Polar.Table) (A B u k : ℕ) (hi : i < k) :
    Degree (i*M+M) (fun z : Fin k → ℝ =>
      atLine i a M c A B u (fun l => z ⟨l.val,l.isLt.trans hi⟩) (z ⟨i,hi⟩)) := by
  let p (l : Fin i) : Fin k := ⟨l.val,l.isLt.trans hi⟩
  let term (j : ℕ) (z : Fin k → ℝ) :=
    sectionAt (a+1) M c A B (fun l => z (p l)) (j*(M+1)^a+u) * z ⟨i,hi⟩ ^ j
  have each (j : ℕ) (hj : j < M+1) : Degree (i*M+M) (term j) := by
    have base : Degree 1 (fun z : Fin k → ℝ => z ⟨i,hi⟩) := .coord _
    exact (reindex (section_degree _ _ _ _ _ _ _) p).mul
      ((pow_deg base j).raise (by rw [Nat.mul_one]; omega))
  have all : ∀ r ≤ M+1, Degree (i*M+M)
      (fun z => ∑ j ∈ range r, term j z) := by
    intro r
    induction r with
    | zero =>
      intro _
      simp only [range_zero,sum_empty]
      exact (Degree.const _).raise (Nat.zero_le _)
    | succ j ih =>
      intro hj
      simp only [sum_range_succ]
      exact (ih (by omega)).add (each j hj)
  exact all _ le_rfl

#print axioms atGrid_eq
#print axioms line_degree
end
end Bridge.Workspace.Triangular.BoxCut
