import SolverTriangularAxisLaw
import SolverTriangularRealize
import SolverTriangularLayout

namespace Bridge.Workspace.Triangular.LocalAxis
open LeanCanny.ETR FiniteDrawing.FiniteZero Boundary Complexity
open Bridge.Emit (ones)
open BoxSyntax (square minus square_eval minus_eval)
open SectionTerms (onVector applyAt placed applyAt_space)
noncomputable section

def term (n k : ℕ) (P h : Term) :=
  (square (BoxCut.place n k (1+k) 0 1 P)).add
    (square (minus (applyAt n (1+k) 0 h) (.var 0)))

def bound (n k : ℕ) (P h : Term) := (term n k P h).toData.size + 2

def energy (n k : ℕ) (P h : Term) (p : Fin (1+k) → ℝ) (x : Fin n → ℝ) :=
  BoxCut.run n P (BoxCut.tail 1 k p) x ^ 2 + (onVector n h x - p ⟨0,by omega⟩)^2

theorem term_eval (n k : ℕ) (P h : Term) (p : Fin (1+k) → ℝ)
    (t : ℝ) (x : Fin n → ℝ) (y : ℝ) :
    (term n k P h).eval (Syntax.env p t x y) = energy n k P h p x := by
  have fit : 0+n ≤ n := by omega
  have eq : ∀ j : Fin n, x ⟨0+j.val,by omega⟩ = x j := by intro j; simp
  rw [term,Term.eval,square_eval,square_eval,minus_eval,
    BoxCut.place_eval (k:=k) (a:=1) (offset:=0) p t x y P x le_rfl fit eq,
    placed (offset:=0) p t x y h x fit eq,Term.eval,Syntax.env_low p t x y ⟨0,by omega⟩]
  rfl

theorem energy_zero {k : ℕ} (n : ℕ) (P h : Term) (z : Fin k → ℝ) (v : ℝ) :
    {x | energy n k P h (params z v) x = 0} =
      Sweep.fiber (BoxCut.domain n P z) (onVector n h) v := by
  have top : BoxCut.tail 1 k (params z v) = z := BoxCut.tail_join le_rfl _ _
  have low : params z v ⟨0,by omega⟩ = v := by simp [params,BoxCut.join]
  ext x
  change energy n k P h (params z v) x = 0 ↔ BoxCut.run n P z x = 0 ∧ onVector n h x = v
  rw [energy,top,low,add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _),
    sq_eq_zero_iff,sq_eq_zero_iff,sub_eq_zero]

theorem energy_degree (n k : ℕ) (P h : Term) (p : Fin (1+k) → ℝ) :
    FiniteDrawing.FiniteZero.Degree (bound n k P h) (energy n k P h p) := by
  let w := fun x : Fin n → ℝ => Syntax.env p 0 x 0
  have low (j : ℕ) : FiniteDrawing.FiniteZero.Degree 1 (fun x => w x j) := by
    unfold w Syntax.env Formula.extend Syntax.extend
    split_ifs <;> first | exact .coord _ | exact (FiniteDrawing.FiniteZero.Degree.const _).raise (by decide)
  have e := Syntax.substitute (Syntax.base_degree (term n k P h)) low
  simp only [w,term_eval] at e
  exact e.raise (Nat.le_add_right _ _)

theorem term_space {X : Type} {s : X → Word} {k n : X → ℕ} {P h : X → Term}
    (hn : Space s (fun x => ones (n x))) (hk : Space s (fun x => ones (k x)))
    (hp : Space s (fun x => (P x).toData.toBits)) (hh : Space s (fun x => (h x).toData.toBits)) :
    Space s (fun x => (term (n x) (k x) (P x) (h x)).toData.toBits) := by
  have o := Space.unaryConst s 1
  have z := Space.unaryConst s 0
  have dim := o.unaryAdd hk
  exact (BoxSyntax.square_space (BoxCut.place_space hn hk dim z o hp)).addTerm
    (BoxSyntax.square_space (BoxSyntax.minus_space (applyAt_space hn dim z hh) z.variableTerm))

#print axioms energy_zero
#print axioms term_space
end
end Bridge.Workspace.Triangular.LocalAxis
