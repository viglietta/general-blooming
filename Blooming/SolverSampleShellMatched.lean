import SolverSampleShellSpread

noncomputable section
namespace TriangleTree.Book.Jacket
open SaddleShell
open scoped Classical
set_option maxHeartbeats 400000

variable {ι κ : Type*} {L : ι → Side} {K : κ → Side}
  {μ t τ φ D : ℝ} {P Q : Point} {i j : ι} {k : κ} {I H : Side} {b : Bool}

namespace Spread
open Polygon Layout
variable {n m k : ℕ} {α β : Type}

def Matched (s : Fin (n+1) → Side) (t : Fin (m+1) → Side) (i : Fin (n+1))
    (j : Fin (m+1)) (b rev : Bool) (D : ℝ) :=
  ∀ f, ∃ a > 0, Travel (s i) (s (adj i (xor rev f))) b D a ∧
    Travel (t j) (t (adj j f)) b D a

theorem spine (e : α ≃ Fin n) (g : β ≃ Fin m)
    (A : Polygon (2*n+3)) (C : Polygon (2*m+3))
    (ψ : α → ℝ) (χ : β → ℝ)
    (x : A.Fits μ) (y : C.Fits μ) (h : Aperture μ φ) :
    Matched (C.sides (right g χ μ φ)) (A.sides (left e g A C ψ μ φ))
      ((support .right g).atSide none) ((support .left e).atSide none)
      false true (offset μ φ) := by
  intro f
  apply send C A _ _ y x h false true f
  · rw [right,paint_hinge]; rfl
  · rw [left,paint_hinge]; rfl
  · exact ordinaryR g χ _ _ _ _
  rw [left,paint_free _ _ _ (free_adj _ _ _),leftFree,around_eq A]

variable (A : Polygon n) (C : Polygon k) (i : Fin (n+1)) (b : Bool)

def fan (μ φ : ℝ) (j : Fin (k+1)) :=
  if j = 0 then -sign b * offset μ φ else
    around 0 (route A C i 0 b (!b) μ φ) (sign b * μ^10) j

theorem free_fan (x : A.Fits μ) (y : C.Fits μ) (h : Aperture μ φ)
    (j : Fin (k+1)) (z : j ≠ 0) : Proper μ b (fan A C i b μ φ j) := by
  rw [fan,ite_eq_right z]
  exact around_ok (route_range A C i 0 x y h b (!b)) (nominal h.small b) _ _

theorem fan_bound (x : A.Fits μ) (y : C.Fits μ) (h : Aperture μ φ) :
    Bounded μ (fan A C i b μ φ) := by
  intro j
  by_cases z : j = 0
  · rw [fan,ite_eq_left z]
    exact shaft h b
  exact (free_fan A C i b x y h j z).2

theorem blade (x : A.Fits μ) (y : C.Fits μ) (h : Aperture μ φ)
    (s : Fin (n+1) → ℝ) (z : s i = -sign b * offset μ φ)
    (p : ∀ f, s (adj i f) = sign b * μ^10) :
    Matched (A.sides s) (C.sides (fan A C i b μ φ)) i 0 b (!b) (offset μ φ) := by
  intro f
  apply send A C _ _ x y h b (!b) f
  · exact z
  · simp only [fan,ite_true]
  · exact p _
  rw [fan,ite_eq_right (adj_other C 0 f).symm,around_eq C]

#print axioms spine
#print axioms blade
#print axioms fan_bound
end Spread
end TriangleTree.Book.Jacket
