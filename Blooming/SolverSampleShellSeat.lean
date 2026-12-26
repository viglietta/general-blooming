import SolverSampleShellRoute
import SolverFanBallOrder

noncomputable section
namespace TriangleTree.Book.Jacket
open SaddleShell
open scoped Classical
set_option maxHeartbeats 400000

variable {ι κ : Type*} {L : ι → Side} {K : κ → Side}
  {μ t τ φ D : ℝ} {P Q : Point} {i j : ι} {k : κ} {I H : Side} {b : Bool}

namespace Layout
open Polygon
variable {n : ℕ} {α : Type} (D : Layout α n)
  (d : SaddleKin.Side) (e : α ≃ Fin n)

def paint (shaft : Option α → ℝ) (loose : Fin (n+1) → ℝ) (i : Fin (n+1)) :=
  if h : ∃ j, D.atSide j = i then shaft h.choose else loose i

theorem paint_hinge (shaft : Option α → ℝ) (loose : Fin (n+1) → ℝ) (j : Option α) :
    D.paint shaft loose (D.atSide j) = shaft j := by
  unfold paint
  split
  next h => exact congrArg shaft (D.inj h.choose_spec)
  next h => exact (h ⟨j,rfl⟩).elim

theorem paint_free (shaft : Option α → ℝ) (loose : Fin (n+1) → ℝ)
    {i : Fin (n+1)} (v : D.free i) : D.paint shaft loose i = loose i :=
  dite_eq_right (by rintro ⟨k,r⟩; exact v k r)

theorem free_adj (k : Option α) (f : Bool) : D.free (adj (D.atSide k) f) := by
  intro i
  cases f
  · exact fun h => D.gap i k (eq_sub_iff_add_eq.mp h)
  exact fun h => D.gap k i h.symm

def central (f : Bool) := adj ((support d e).atSide none) f

theorem spinal (f : Bool) :
    (central .left e f).val = if f then 2*n+2 else 2*n := by
  let j := (support .left e).atSide none
  have r : j.val = 2*n+1 := rfl

  cases f
  · have w := congrArg Fin.val (sub_add_cancel j 1)
    rw [Fin.val_add_one,r] at w
    change (j-1).val = 2*n
    split at w <;> omega
  change (j+1).val = 2*n+2
  rw [Fin.val_add_one]
  split
  next h => rw [h,Fin.val_last] at r; omega
  exact congrArg (·+1) r

theorem bar_clear (k : α) (f g : Bool) :
    adj ((support .left e).atSide (some k)) f ≠ central .left e g := by
  let j := (support .left e).atSide (some k)
  have r : j.val = 2*(e k).val := rfl
  have v := spinal e g
  have le : (central .left e g).val ≤ 2*n+2 := by split at v <;> omega
  intro h
  cases f
  · have z := congrArg Fin.val (eq_sub_iff_add_eq.mp
      (show central .left e g = j-1 from h.symm))
    rw [Fin.val_add_one] at z
    split at z
    next q => rw [q,Fin.val_last] at le; omega
    split at v <;> omega
  have z := congrArg Fin.val (show j+1 = central .left e g from h)
  rw [Fin.val_add_one] at z
  split at z
  next q => rw [q,Fin.val_last] at r; omega
  split at v <;> omega

#print axioms free_adj
#print axioms bar_clear
end Layout
end TriangleTree.Book.Jacket
