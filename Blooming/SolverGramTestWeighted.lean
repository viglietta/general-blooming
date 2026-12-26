import SolverGramTestMoments

namespace FiniteDrawing.FiniteZero.Features
open Finset Complexity Bridge.Workspace
open Bridge.Emit (ones)

variable {X : Type} {s : X → Word} {d k : X → ℕ}
  {α : X → Type} [∀ x, Fintype (α x)]
  {σ : ∀ x, α x → Fin (d x) → ℤ} {q f : ∀ x, α x → ℤ}

namespace Weighted

theorem sumRange {b : X → ℕ} {F : ∀ x, ℕ → α x → ℤ} (hb : Short s b)
    (h : ∀ {Y : Type} {u : Y → Word} (x : Y → X) {j : Y → ℕ},
      Space u (fun y => s (x y)) → Short u j →
      Weighted (α:=fun y => α (x y)) (d:=fun y => d (x y)) u
        (fun y => σ (x y)) (fun y => q (x y)) (fun y => F (x y) (j y))) :
    Weighted s σ q (fun x a => ∑ i ∈ range (b x), F x i a) := by
  intro Y u x n t hx hn ht
  have row : IntFamily u (fun y i => ∑ a, F (x y) i a * ∏ j ∈ range (n y),
      atom (σ (x y) a) (q (x y) a) (t y j)) := by
    intro Z v y i hy hi
    exact h (x ∘ y) (j:=i) (hx.lift y hy) hi id (t:=fun z => t (y z)) (Space.id v) (hn.lift y hy)
      (fun {_ _} w {_} hw hj => ht (y ∘ w) (hy.lift w hw) hj)
  apply (row.sum (hb.lift x hx)).change
  intro y
  simp only [sum_mul]
  rw [sum_comm]

theorem timesBlock (h : Weighted s σ q f) {b : X → ℕ} {r : X → ℕ → ℕ}
    (hb : Space s (fun x => ones (b x))) (hr : Columns s r) :
    Weighted s σ q (fun x a => f x a * ∏ j ∈ range (b x), atom (σ x a) (q x a) (r x j)) := by
  intro Y u x n t hx hn ht
  let block (y : Y) (j : ℕ) := if j < b (x y) then r (x y) j else t y (j - b (x y))
  have cols : Columns u block := by
    intro Z v y j hy hj
    have len := (Short.ofUnary hb).lift (x ∘ y) (hx.lift y hy)
    apply (Short.cond (hj.lt_bit len) (hr (x ∘ y) (hx.lift y hy) hj) (ht y hy (hj.sub len))).change
    intro z
    simp [block]
  apply (h x (t:=block) hx ((hb.lift x hx).unaryAdd hn) cols).change
  intro y
  apply sum_congr rfl
  intro a _
  rw [prod_range_add,mul_assoc]
  congr 1
  congr 1
  · apply prod_congr rfl
    intro j hj
    simp [block,mem_range.mp hj]
  · apply prod_congr rfl
    intro j _
    simp [block]

theorem timesAtom (h : Weighted s σ q f) {i : X → ℕ} (hi : Short s i) :
    Weighted s σ q (fun x a => f x a * atom (σ x a) (q x a) (i x)) := by
  have col : Columns s (fun x _ => i x) := by
    intro Y u x j hx _
    exact hi.lift x hx
  apply Weighted.change (f:=fun x a => f x a * ∏ j ∈ range 1, atom (σ x a) (q x a) (i x))
    (h.timesBlock (r:=fun x _ => i x) (Space.unaryConst s 1) col)
  intro x a
  simp

theorem timesCode (h : Weighted s σ q f) {i : X → ℕ} (hd : Short s d)
    (hk : Space s (fun x => ones (k x))) (hi : Short s i) :
    Weighted s σ q (fun x a => f x a * codeValue (k x) (σ x a) (i x)) := by
  have col : Columns s (fun x => Radix.get (d x+1) (i x)) := by
    intro Y u x j hx hj
    exact (hd.succ.lift x hx).radixGet (hi.lift x hx) hj
  apply Weighted.change (f:=fun x a => f x a * ∏ j ∈ range (2*k x),
      atom (σ x a) (q x a) (Radix.get (d x+1) (i x) j))
    (h.timesBlock (r:=fun x => Radix.get (d x+1) (i x))
      ((Space.unaryConst s 2).unaryMul hk) col)
  intro x a
  unfold codeValue
  congr 1
  apply prod_congr rfl
  intro j _
  have lt : Radix.get (d x+1) (i x) j < d x+1 := Nat.mod_lt _ (Nat.succ_pos _)
  simp [atom,lt.ne]

end Weighted

open scoped Classical in
theorem gram_moments (hd : Short s d) (hk : Space s (fun x => ones (k x)))
    (ternary : ∀ x a i, σ x a i = -1 ∨ σ x a i = 0 ∨ σ x a i = 1)
    (inj : ∀ x, Function.Injective (σ x)) (card : ∀ x, Fintype.card (α x) ≤ 2^(k x))
    (h : Moments s σ q) (w : Weighted s σ q f) :
    Space s (fun x => [decide (∃ a, f x a = 0)]) := by
  apply gram_space σ f hd hk ternary inj card
  · intro Y u x i j hx hi hj
    have start : Weighted (α:=fun y => α (x y)) (d:=fun y => d (x y)) u
        (fun y => σ (x y)) (fun y => q (x y)) (fun y => f (x y)) := w.lift x hx
    have first : Weighted (α:=fun y => α (x y)) (d:=fun y => d (x y)) u
        (fun y => σ (x y)) (fun y => q (x y)) (fun y a => f (x y) a *
          codeValue (k (x y)) (σ (x y) a) (i y)) :=
      start.timesCode (hd.lift x hx) (hk.lift x hx) hi
    have second : Weighted (α:=fun y => α (x y)) (d:=fun y => d (x y)) u
        (fun y => σ (x y)) (fun y => q (x y)) (fun y a => f (x y) a *
          codeValue (k (x y)) (σ (x y) a) (i y) * codeValue (k (x y)) (σ (x y) a) (j y)) :=
      first.timesCode (hd.lift x hx) (hk.lift x hx) hj
    exact second.extract
  · intro Y u x i hx hi
    have base : Weighted s σ q (fun _ _ => 1) := h.one
    have start : Weighted (α:=fun y => α (x y)) (d:=fun y => d (x y)) u
        (fun y => σ (x y)) (fun y => q (x y)) (fun _ _ => 1) := base.lift x hx
    have row : Weighted (α:=fun y => α (x y)) (d:=fun y => d (x y)) u
        (fun y => σ (x y)) (fun y => q (x y)) (fun y a => 1 *
          codeValue (k (x y)) (σ (x y) a) (i y)) :=
      start.timesCode (hd.lift x hx) (hk.lift x hx) hi
    apply row.extract.change
    intro y
    simp only [one_mul]

#print axioms gram_moments
end FiniteDrawing.FiniteZero.Features
