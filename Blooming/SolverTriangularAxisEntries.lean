import SolverTriangularAxisTop
import SolverTriangularEquation
import SolverTriangularCoeff

namespace Bridge.Workspace.Triangular.LocalAxis
open Complexity Finset Rewrite LeanCanny.ETR
open Bridge.Emit (ones)
noncomputable section

def entry (k M : ℕ) (c : Polar.Table) (A b u H t : ℕ) : ℤ :=
  ∑ v ∈ range ((M+1)^k),
    c (A*(M+1)^(1+k)+(v*(M+1)^1+u)) b *
      ∏ l ∈ range k, (digits H t l : ℤ) ^ digits M v l

theorem entry_eval (k M : ℕ) (c : Polar.Table) (A b u H t : ℕ) :
    rows M c A (fun l : Fin k => (digits H t l.val : ℝ)) b u =
      (entry k M c A b u H t : ℝ) := by
  simp only [rows,BoxCut.sectionAt,entry,Int.cast_sum,Int.cast_mul,
    Int.cast_prod,Int.cast_pow,Int.cast_natCast]
  refine sum_congr rfl fun v _ => congrArg (_ * ·) ?_
  exact prod_congr rfl fun l hl => by simp [Formula.extend,mem_range.mp hl]

variable {X : Type} {s : X → Word} {k M A b u H t : X → ℕ} {c : X → Polar.Table}

theorem entry_space (hk : Space s (fun x => ones (k x))) (hM : Short s M)
    (hc : Walk.Entries s c) (hA : Short s A) (hb : Short s b) (hu : Short s u)
    (hH : Short s H) (ht : Short s t) :
    ExactInt s (fun x => entry (k x) (M x) (c x) (A x) (b x) (u x) (H x) (t x)) := by
  have one : Space s (fun _ => ones 1) := Space.unaryConst s 1
  have left := hA.mul (hM.succ.radixPow (one.unaryAdd hk))
  have middle := hM.succ.radixPow one
  let part (x : X) (v : ℕ) :=
    c x (A x*(M x+1)^(1+k x)+(v*(M x+1)^1+u x)) (b x) *
      ∏ l ∈ range (k x), (digits (H x) (t x) l : ℤ) ^ digits (M x) v l
  have sub : IntFamily s part := by
    intro Y p x r hx hr
    have addr := (left.lift x hx).add ((hr.mul (middle.lift x hx)).add (hu.lift x hx))
    have digit : IntFamily p (fun y l => (digits (H (x y)) (t (x y)) l : ℤ) ^
        digits (M (x y)) (r y) l) := by
      intro V w y l hy hl
      have co := hx.lift y hy
      have base := digits_space (hH.lift (x ∘ y) co) (ht.lift (x ∘ y) co) hl
      exact base.exactInt.pow (digits_space (hM.lift (x ∘ y) co) (hr.lift y hy) hl)
    exact (hc x hx addr (hb.lift x hx)).mul (digit.prod ((Short.ofUnary hk).lift x hx))
  exact sub.sum (hM.succ.radixPow hk)

#print axioms entry_space
end
end Bridge.Workspace.Triangular.LocalAxis
