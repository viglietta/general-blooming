import SolverSmallScheme

noncomputable section
namespace TriangleTree.SmallTest
open Finset Bridge.Workspace Bridge.Workspace.Triangular.BoxCut
open FiniteDrawing.FiniteZero.Thom
open scoped Classical
set_option maxHeartbeats 200000

open LeanCanny.ETR
variable {X : Type} {E : X → ℕ → ℝ} {u v : X → ℝ}

def Expr (E : X → ℕ → ℝ) (u : X → ℝ) := ∃ f : Term, ∀ x, f.eval (E x) = u x

namespace Expr
theorem plus (a : Expr E u) (b : Expr E v) : Expr E (fun x => u x + v x) := by
  obtain ⟨f,h⟩ := a
  obtain ⟨g,k⟩ := b
  exact ⟨.add f g,fun x => congrArg₂ (· + ·) (h x) (k x)⟩
theorem times (a : Expr E u) (b : Expr E v) : Expr E (fun x => u x * v x) := by
  obtain ⟨f,h⟩ := a
  obtain ⟨g,k⟩ := b
  exact ⟨.mul f g,fun x => congrArg₂ (· * ·) (h x) (k x)⟩
theorem integer (E : X → ℕ → ℝ) (m : ℤ) : Expr E (fun _ => (m:ℝ)) :=
  ⟨.const m,fun _ => rfl⟩
theorem entry (E : X → ℕ → ℝ) (j : ℕ) : Expr E (fun x => E x j) :=
  ⟨.var j,fun _ => rfl⟩
theorem equal (a : Expr E u) (b : ∀ x, u x = v x) : Expr E v := (funext b) ▸ a
end Expr

structure Poly {ι : Type} (F : (ι → ℝ) → ℝ) : Prop where
  run : ∀ {X : Type} {E : X → ℕ → ℝ} {g : X → ι → ℝ},
    (∀ i, Expr E (fun x => g x i)) → Expr E (fun x => F (g x))

namespace Poly
variable {ι κ : Type} {F G : (ι → ℝ) → ℝ}
theorem arg (i : ι) : Poly (fun v => v i) := by constructor; intro X E g r; exact r i
theorem integer (n : ℤ) : Poly (ι:=ι) (fun _ => (n:ℝ)) := by
  constructor; intro X E g r
  exact Expr.integer E n
theorem zero : Poly (ι:=ι) (fun _ => (0:ℝ)) := by simpa using integer (ι:=ι) 0
theorem one : Poly (ι:=ι) (fun _ => (1:ℝ)) := by simpa using integer (ι:=ι) 1
theorem add (f : Poly F) (g : Poly G) : Poly (fun x => F x + G x) := by
  constructor; intro X E v r; exact (f.run r).plus (g.run r)
theorem mul (f : Poly F) (g : Poly G) : Poly (fun x => F x * G x) := by
  constructor; intro X E v r; exact (f.run r).times (g.run r)
theorem sub (f : Poly F) (g : Poly G) : Poly (fun x => F x - G x) := by
  simpa [sub_eq_add_neg] using f.add ((integer (ι:=ι) (-1)).mul g)
theorem sq (f : Poly F) : Poly (fun x => F x ^ 2) := by simpa [pow_two] using f.mul f

theorem comp {w : (κ → ℝ) → ι → ℝ} (f : Poly F) (g : ∀ i, Poly (fun v => w v i)) :
    Poly (fun x => F (w x)) := by
  constructor; intro X E v r
  exact f.run (g:=fun x => w (v x)) (fun i => (g i).run r)

#print axioms comp
end Poly
end TriangleTree.SmallTest
