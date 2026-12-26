import SolverSampleShellContact
import SolverSampleShellMatched

noncomputable section
namespace TriangleTree.Book.Jacket
open SaddleShell
open scoped Classical
set_option maxHeartbeats 400000

variable {ι κ : Type*} {L : ι → Side} {K : κ → Side}
  {μ t τ φ D : ℝ} {P Q : Point} {i j : ι} {k : κ} {I H : Side} {b : Bool}

namespace Spread
open Polygon Layout
variable {n m k : ℕ} {α β : Type} (e : α ≃ Fin n) (g : β ≃ Fin m)
  (A : Polygon (2*n+3)) (C : Polygon (2*m+3)) (ψ : α → ℝ) (χ : β → ℝ)

theorem mark_left (x : A.Fits μ) (y : C.Fits μ) (h : Aperture μ φ)
    (i : Fin (2*n+3+1)) (u : (support .left e).free i)
    (m : RimAt (A.sides (left e g A C ψ μ φ)) i P) :
    Part (A.sides (left e g A C ψ μ φ)) none μ P (some (kind e i,i)) := by
  refine ⟨m,Proper.active ?_ (left_ok e g A C x y h i),by intros _ w; cases w⟩
  exact paint_free _ _ _ u

theorem link_shift (μ φ : ℝ) :
    right g χ μ φ (link m) = μ^10 := by
  rw [right,paint_free _ _ _ (link_free g)]
  exact one_mul _

theorem mark_right (h : Aperture μ φ)
    (i : Fin (2*m+3+1)) (u : (support .right g).free i)
    (z : i ≠ link m)
    (q : RimAt (C.sides (right g χ μ φ)) i P) :
    Part (C.sides (right g χ μ φ)) (some (link m)) μ P (some (false,i)) := by
  have x : right g χ μ φ i = sign false * μ^10 := paint_free _ _ _ u
  refine ⟨q,Proper.active (I:=C.sides (right g χ μ φ) i) x (nominal h.small false),?_⟩
  intro j e
  cases e
  refine ⟨z,rfl,?_⟩
  change right g χ μ φ i ≤ right g χ μ φ (link m)
  rw [x,link_shift,show sign false = 1 from rfl,one_mul]

theorem mark_link {K : Fin (2*m+3+1) → Side} (q : RimAt K (link m) P) :
    Part K (some (link m)) μ P none :=
  .inr ⟨_,rfl,q⟩

theorem near_link (μ φ : ℝ) (f : Bool) :
    right g χ μ φ (adj (link m) f) = right g χ μ φ (link m) := by
  have u : (support .right g).free (adj (link m) f) := by
    rw [free_iff]
    have z : (link m).val = 2*m+2 := rfl
    change (adj (link m) f).val ≠ 2*m ∧ ((adj (link m) f).val < 2*m → _)
    cases f
    · have w := congrArg Fin.val (sub_add_cancel (link m) 1)
      rw [Fin.val_add_one,z] at w
      simp only [adj,Bool.false_eq_true,ite_false]
      split at w <;> omega
    simp only [adj,ite_true,Fin.val_add_one]
    split
    next q => rw [q,Fin.val_last] at z; omega
    omega
  rw [link_shift,right,paint_free _ _ _ u]
  exact one_mul _

theorem mark_blade {j : ℕ} (H : Polygon j) (D : Polygon k)
    (i : Fin (j+1)) (x : H.Fits μ) (y : D.Fits μ)
    (h : Aperture μ φ) (u : Fin (k+1)) (z : u ≠ 0)
    (p : RimAt (D.sides (fan H D i b μ φ)) u P) :
    Part (D.sides (fan H D i b μ φ)) none μ P (some (b,u)) :=
  ⟨p,Proper.active rfl (free_fan H D i b x y h u z),by intros _ w; cases w⟩

#print axioms mark_left
#print axioms mark_right
#print axioms near_link
#print axioms mark_blade
end Spread
end TriangleTree.Book.Jacket
