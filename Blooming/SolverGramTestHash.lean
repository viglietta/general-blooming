import SolverGramTestWeighted

namespace FiniteDrawing.FiniteZero.Features
open Finset Complexity Bridge.Workspace
open Bridge.Emit (ones)

variable {X : Type} {s : X → Word} {d k : X → ℕ}
  {α : X → Type} [∀ x, Fintype (α x)]
  {σ : ∀ x, α x → Fin (d x) → ℤ} {q f : ∀ x, α x → ℤ}

def labelVal {d : ℕ} (m : ℕ) (v : Fin d → ℤ) :=
  ∑ j : Fin d, ((3^j.val % m : ℕ) : ℤ) * (v j + 1)

variable {m i : X → ℕ} {b : X → ℤ}

namespace Weighted

theorem timesLabel (h : Weighted s σ q f) (hd : Short s d)
    (hm : Short s m) (pos : ∀ x, 0 < m x) :
    Weighted s σ q (fun x a => f x a * labelVal (m x) (σ x a)) := by
  let term (x : X) (j : ℕ) (a : α x) :=
    ((3^j % m x : ℕ) : ℤ) * (f x a * atom (σ x a) (q x a) (j+1) + f x a)
  have terms : Weighted s σ q (fun x a => ∑ j ∈ range (d x), term x j a) := by
    apply Weighted.sumRange (F:=term) hd
    intro Y u x j hx hj
    have base : Weighted (α:=fun y => α (x y)) (d:=fun y => d (x y)) u
        (fun y => σ (x y)) (fun y => q (x y)) (fun y => f (x y)) := h.lift x hx
    have extra : Weighted (α:=fun y => α (x y)) (d:=fun y => d (x y)) u
        (fun y => σ (x y)) (fun y => q (x y)) (fun y a => f (x y) a *
          atom (σ (x y) a) (q (x y) a) (j y+1)) := base.timesAtom hj.succ
    have both : Weighted (α:=fun y => α (x y)) (d:=fun y => d (x y)) u
        (fun y => σ (x y)) (fun y => q (x y)) (fun y a => f (x y) a *
          atom (σ (x y) a) (q (x y) a) (j y+1) + f (x y) a) := extra.add (g:=fun y => f (x y)) base
    have coef := (Short.const u 3).powRem hj (hm.lift x hx) (fun y => pos (x y))
    intro Z v y n t hy hn ht
    exact both.scale coef.exactInt y (t:=t) hy hn ht
  apply terms.change
  intro x a
  rw [labelVal,mul_sum,← Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl
  intro j _
  have ne : j.val+1 ≠ d x+1 := by omega
  simp only [term,atom,ne,↓reduceIte,token,dite_eq_left j.isLt,Fin.eta]
  ring

theorem timesError (h : Weighted s σ q f) (hd : Short s d)
    (hm : Short s m) (pos : ∀ x, 0 < m x) (hi : Short s i) :
    Weighted s σ q (fun x a => f x a * (labelVal (m x) (σ x a) - (i x : ℤ))) := by
  have v : Weighted s σ q (fun x a => f x a * labelVal (m x) (σ x a)) :=
    h.timesLabel hd hm pos
  have c : Weighted s σ q (fun x a => (i x : ℤ) * f x a) := h.scale hi.exactInt
  have diff : Weighted s σ q (fun x a => f x a * labelVal (m x) (σ x a) - (i x : ℤ) * f x a) :=
    v.sub (g:=fun x a => (i x : ℤ) * f x a) c
  apply diff.change
  intro x a
  ring

theorem timesQueryError (h : Weighted s σ q f) (hd : Short s d) (hb : ExactInt s b) :
    Weighted s σ q (fun x a => f x a * (q x a - b x)) := by
  have v : Weighted s σ q (fun x a => f x a * atom (σ x a) (q x a) (d x+1)) :=
    h.timesAtom hd.succ
  have c : Weighted s σ q (fun x a => b x * f x a) := h.scale hb
  have diff : Weighted s σ q (fun x a =>
      f x a * atom (σ x a) (q x a) (d x+1) - b x * f x a) := v.sub (g:=fun x a => b x * f x a) c
  apply diff.change
  intro x a
  simp [atom]
  ring

end Weighted

open scoped Classical

variable (σ : ∀ x, α x → Fin (d x) → ℤ) (q : ∀ x, α x → ℤ)
    (hd : Short s d) (hk : Space s (fun x => ones (k x)))
    (ternary : ∀ x a j, σ x a j = -1 ∨ σ x a j = 0 ∨ σ x a j = 1)
    (inj : ∀ x, Function.Injective (σ x)) (card : ∀ x, Fintype.card (α x) ≤ 2^(k x))
    (h : Moments s σ q) (hm : Short s m) (pos : ∀ x, 0 < m x) (hi : Short s i)

include hd hk ternary inj card h hm pos hi

theorem hash_space :
    Space s (fun x => [decide (∃ a, labelVal (m x) (σ x a) = (i x : ℤ))]) := by
  have one : Weighted s σ q (fun _ _ => 1) := h.one
  have penalty : Weighted s σ q (fun x a => 1 * (labelVal (m x) (σ x a) - (i x : ℤ))) :=
    one.timesError hd hm pos hi
  apply (gram_moments (σ:=σ) (q:=q) (f:=fun x a => 1 * (labelVal (m x) (σ x a) - (i x : ℤ)))
    hd hk ternary inj card h penalty).change
  intro x
  simp only [one_mul,sub_eq_zero]

theorem query_space (hb : ExactInt s b) :
    Space s (fun x => [decide (∃ a, labelVal (m x) (σ x a) = (i x : ℤ) ∧ q x a = b x)]) := by
  have one : Weighted s σ q (fun _ _ => 1) := h.one
  let L (x : X) (a : α x) := labelVal (m x) (σ x a) - (i x : ℤ)
  let Q (x : X) (a : α x) := q x a - b x
  have l : Weighted s σ q (fun x a => 1 * L x a) := one.timesError hd hm pos hi
  have ll : Weighted s σ q (fun x a => 1 * L x a * L x a) := l.timesError hd hm pos hi
  have r : Weighted s σ q (fun x a => 1 * Q x a) := one.timesQueryError hd hb
  have rr : Weighted s σ q (fun x a => 1 * Q x a * Q x a) := r.timesQueryError hd hb
  let P (x : X) (a : α x) := 1 * L x a * L x a + 1 * Q x a * Q x a
  have penalty : Weighted s σ q P := ll.add (g:=fun x a => 1 * Q x a * Q x a) rr
  apply (gram_moments (σ:=σ) (q:=q) (f:=P) hd hk ternary inj card h penalty).change
  intro x
  simp only [List.cons.injEq,and_true]
  rw [Bool.eq_iff_iff,decide_eq_true_eq,decide_eq_true_eq]
  apply exists_congr
  intro a
  rw [show P x a = L x a ^ 2 + Q x a ^ 2 by simp [P,sq],
    add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _),sq_eq_zero_iff,sq_eq_zero_iff]
  simp only [L,Q,sub_eq_zero]

#print axioms hash_space
#print axioms query_space
end FiniteDrawing.FiniteZero.Features
