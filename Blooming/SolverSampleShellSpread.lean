import SolverSampleShellSeat
import SolverSampleShellScale
import SolverSampleShellCorners

noncomputable section
namespace TriangleTree.Book.Jacket
open SaddleShell
open scoped Classical
set_option maxHeartbeats 400000

variable {ι κ : Type*} {L : ι → Side} {K : κ → Side}
  {μ t τ φ D : ℝ} {P Q : Point} {i j : ι} {k : κ} {I H : Side} {b : Bool}

namespace Spread
open Polygon Layout
variable {n m : ℕ} {α β : Type} (e : α ≃ Fin n) (g : β ≃ Fin m)
  (A : Polygon (2*n+3)) (C : Polygon (2*m+3)) (ψ : α → ℝ) (χ : β → ℝ)

def tilt (b : Bool) (μ φ : ℝ) (ψ : α → ℝ) : Option α → ℝ
  | none => -sign false * offset μ φ
  | some k => -sign b * offset μ (ψ k)

def leftFree (μ φ : ℝ) := around ((support .left e).atSide none)
  (route C A ((support .right g).atSide none) ((support .left e).atSide none) false true μ φ)
  (sign true * μ^10)

def left (μ φ : ℝ) := (support .left e).paint
  (tilt true μ φ ψ) (leftFree e g A C μ φ)

def right (μ φ : ℝ) := (support .right g).paint
  (tilt false μ φ χ) (fun _ => sign false * μ^10)

def kind (i : Fin (2*n+3+1)) : Bool :=
  if ∃ f, i = central .left e f then false else true

theorem ordinaryL (k : α) (f : Bool) (μ φ : ℝ) :
    left e g A C ψ μ φ (adj ((support .left e).atSide (some k)) f) = sign true * μ^10 := by
  rw [left,paint_free _ _ _ (free_adj _ _ _),leftFree]
  exact around_ne (bar_clear e k f)

theorem ordinaryR (k : Option β) (f : Bool) (μ φ : ℝ) :
    right g χ μ φ (adj ((support .right g).atSide k) f) = sign false * μ^10 :=
  paint_free _ _ _ (free_adj _ _ _)

theorem left_ok (x : A.Fits μ) (y : C.Fits μ) (h : Aperture μ φ) (i : Fin (2*n+3+1)) :
    Proper μ (kind e i) (leftFree e g A C μ φ i) := by
  unfold kind leftFree
  split
  next u =>
    obtain ⟨f,rfl⟩ := u
    rw [central,around_eq A]
    exact route_range C A _ _ y x h false true f
  next u =>
    rw [around_ne (fun f w => u ⟨f,w⟩)]
    exact nominal h.small true

theorem page_bound {j : ℕ} (D : Layout α j) (b : Bool)
    (h : Aperture μ φ) (l : ∀ k, Aperture μ (ψ k))
    (s : Fin (j+1) → ℝ) (f : ∀ i, |s i| ≤ 3*μ^10/μ) :
    Bounded μ (D.paint (tilt b μ φ ψ) s) := by
  intro i
  rw [paint]
  split
  next u =>
    cases u.choose with
    | none => exact shaft h false
    | some k => exact shaft (l k) b
  exact f _

theorem left_bound (x : A.Fits μ) (y : C.Fits μ)
    (h : Aperture μ φ) (l : ∀ k, Aperture μ (ψ k)) :
    Bounded μ (left e g A C ψ μ φ) :=
  page_bound ψ _ _ h l _ (fun i => (left_ok e g A C x y h i).2)

theorem right_bound (h : Aperture μ φ) (l : ∀ k, Aperture μ (χ k)) :
    Bounded μ (right g χ μ φ) :=
  page_bound χ _ _ h l _ (fun _ => (nominal h.small false).2)

#print axioms ordinaryL
#print axioms left_bound
#print axioms right_bound
end Spread
end TriangleTree.Book.Jacket
