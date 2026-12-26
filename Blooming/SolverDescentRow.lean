import SolverDescentQuery
import SolverCompanionGuard
import SolverBandValid

namespace Bridge.Workspace.Descent.Family
open Complexity SourceSpace ConvexUnfolding GateInit
open Emit (ones)
noncomputable section

variable {A X : Type} {F : Family A X} {g : ∀ a, F.Step a}
variable {Y : Type} {u : Y → Word} {p : Y → Prop} [DecidablePred p]

theorem where_true {f l : Y → Word} (test : Space u (fun y => [decide (p y)]))
    (a : Space (fun z : Subtype p => u z.val) (fun z => f z.val))
    (b : Space u l) (eq : ∀ y, ¬p y → f y = l y) : Space u f := by
  apply (test.cond (Space.whenTrue (p:=p) test a) b).change
  intro y
  by_cases h : p y
  · simp [h]
  · simp [h,eq y h]

theorem width (h : F.Fast g) : Space F.code (fun a => ones (row g a).width) := by
  apply where_true (p:=fun a => 0 < F.rank a) h.live _ (Space.poly (const_poly []))
  · intro a e
    rw [row,dite_eq_right e]
    rfl
  · apply h.width.change
    intro a
    rw [row,dite_eq_left a.property]

theorem src (h : F.Fast g) : Space F.code (fun a => (row g a).src.val) := by
  apply where_true (p:=fun a => 0 < F.rank a) h.live _ (Space.poly (const_poly []))
  · intro a e
    rw [row,dite_eq_right e]
    rfl
  · apply h.src.change
    intro a
    rw [row,dite_eq_left a.property]

theorem dst (h : F.Fast g) : Space F.code (fun a => (row g a).dst.val) := by
  apply where_true (p:=fun a => 0 < F.rank a) h.live _ (Space.poly (const_poly []))
  · intro a e
    rw [row,dite_eq_right e]
    rfl
  · apply h.dst.change
    intro a
    rw [row,dite_eq_left a.property]

theorem live_call (h : F.Fast g) (a : Y → F.Live)
    (i j : ∀ y, Bits (row g (a y).val).width)
    (ctx : Space u (fun y => F.code (a y).val))
    (hi : Space u (fun y => (i y).val)) (hj : Space u (fun y => (j y).val)) :
    Space u (fun y => F.code ((row g (a y).val).call (i y) (j y))) := by
  have eq (y : Y) : row g (a y).val =
      (⟨(g (a y)).width,(g (a y)).src,(g (a y)).dst,(g (a y)).child⟩ : Row A) := by
    rw [row,dite_eq_left (a y).property]
  suffices ∀ R : Y → Row A, R = (fun y =>
        (⟨(g (a y)).width,(g (a y)).src,(g (a y)).dst,(g (a y)).child⟩ : Row A)) →
      ∀ i j : ∀ y, Bits (R y).width,
        Space u (fun y => (i y).val) → Space u (fun y => (j y).val) →
        Space u (fun y => F.code ((R y).call (i y) (j y))) from
    this (fun y => row g (a y).val) (funext eq) i j hi hj
  rintro _ rfl l r hl hr
  exact h.child a l r ctx hl hr

#print axioms live_call
end
end Bridge.Workspace.Descent.Family
