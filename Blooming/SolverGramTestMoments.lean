import SolverGramTest

namespace FiniteDrawing.FiniteZero.Features
open Finset Complexity Bridge.Workspace
open Bridge.Emit (ones)

def atom {d : ℕ} (s : Fin d → ℤ) (q : ℤ) (i : ℕ) : ℤ :=
  if i = d+1 then q else token s i

variable {X : Type} {s : X → Word} {d k : X → ℕ}
  {α : X → Type} [∀ x, Fintype (α x)]

def Moments (s : X → Word) (σ : ∀ x, α x → Fin (d x) → ℤ) (q : ∀ x, α x → ℤ) : Prop :=
  ∀ {Y : Type} {u : Y → Word} (x : Y → X) {n : Y → ℕ} {t : Y → ℕ → ℕ},
    Space u (fun y => s (x y)) → Space u (fun y => ones (n y)) → Columns u t →
    ExactInt u (fun y => ∑ a, ∏ j ∈ range (n y), atom (σ (x y) a) (q (x y) a) (t y j))

def Weighted (s : X → Word) (σ : ∀ x, α x → Fin (d x) → ℤ) (q f : ∀ x, α x → ℤ) : Prop :=
  ∀ {Y : Type} {u : Y → Word} (x : Y → X) {n : Y → ℕ} {t : Y → ℕ → ℕ},
    Space u (fun y => s (x y)) → Space u (fun y => ones (n y)) → Columns u t →
    ExactInt u (fun y => ∑ a, f (x y) a * ∏ j ∈ range (n y),
      atom (σ (x y) a) (q (x y) a) (t y j))

variable {σ : ∀ x, α x → Fin (d x) → ℤ} {q f g : ∀ x, α x → ℤ}

theorem Moments.one (h : Moments s σ q) : Weighted s σ q (fun _ _ => 1) := by
  intro Y u x n t hx hn ht
  apply (h x (t:=t) hx hn ht).change
  intro y
  simp only [one_mul]

namespace Weighted

theorem lift (h : Weighted s σ q f) {Y : Type} {u : Y → Word} (x : Y → X)
    (hx : Space u (fun y => s (x y))) :
    Weighted (α:=fun y => α (x y)) (d:=fun y => d (x y)) u
      (fun y => σ (x y)) (fun y => q (x y)) (fun y => f (x y)) := by
  intro Z v y n t hy hn ht
  exact h (x ∘ y) (t:=t) (hx.lift y hy) hn ht

theorem change (h : Weighted s σ q f) (e : ∀ x a, f x a = g x a) : Weighted s σ q g :=
  (funext fun x => funext (e x) : f = g) ▸ h

theorem extract (h : Weighted s σ q f) : ExactInt s (fun x => ∑ a, f x a) := by
  have c : Columns s (fun _ _ => 0) := by
    intro Y u x i _ _
    exact .const u 0
  apply (h id (t:=fun _ _ => 0) (Space.id s) (Space.unaryConst s 0) c).change
  intro x
  simp

theorem add (h : Weighted s σ q f) (b : Weighted s σ q g) :
    Weighted s σ q (fun x a => f x a + g x a) := by
  intro Y u x n t hx hn ht
  apply ((h x (t:=t) hx hn ht).add (b x (t:=t) hx hn ht)).change
  intro y
  simp only [add_mul,sum_add_distrib]

theorem sub (h : Weighted s σ q f) (b : Weighted s σ q g) :
    Weighted s σ q (fun x a => f x a - g x a) := by
  intro Y u x n t hx hn ht
  apply ((h x (t:=t) hx hn ht).sub (b x (t:=t) hx hn ht)).change
  intro y
  simp only [sub_mul,sum_sub_distrib]

theorem scale (h : Weighted s σ q f) {c : X → ℤ} (hc : ExactInt s c) :
    Weighted s σ q (fun x a => c x * f x a) := by
  intro Y u x n t hx hn ht
  apply ((hc.lift x hx).mul (h x (t:=t) hx hn ht)).change
  intro y
  simp only [mul_sum,mul_assoc]

end Weighted
end FiniteDrawing.FiniteZero.Features
