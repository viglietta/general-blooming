import SolverFanPlanDisplay

noncomputable section
namespace TriangleTree.Blade.Joint
open SaddleKin (V coords)
open SaddleShell (Point Placement)
open FreeNet (Spin turnAt)
open Error (Close allowance slope)
set_option maxHeartbeats 340000

variable {ι α : Type} {a b : ι → Face} {D : FiniteDrawing.Data α}
    {rule : SaddleShell.ContactPolicy} {j : ι → α}
    {e f : Entry a} {d o : V} {z : Spin} {W cost : ℝ}

variable {J : Type}
namespace Plan
namespace Display
variable {P : Plan a b J W cost} {δ : ℝ} {X : Type}
    {addr : X → ι} {panel : X → Panel a J}

open scoped Classical

def register (_inj : Function.Injective addr)
    (good : ∀ i, P.Fits δ (addr i) (panel i)) : P.Display δ where
  item k := if v : ∃ i, addr i = k then some (panel v.choose) else none
  paid k t w := by
    split at w
    · rename_i v
      have u := good v.choose
      rw [v.choose_spec,Option.some.inj w] at u
      exact u
    contradiction

theorem register_at (inj : Function.Injective addr)
    (good : ∀ i, P.Fits δ (addr i) (panel i)) (i : X) :
    (register inj good).item (addr i) = some (panel i) := by
  have v : ∃ k, addr k = addr i := ⟨i,rfl⟩
  change (if z : ∃ k, addr k = addr i then some (panel z.choose) else none) = _
  rw [dite_eq_left v,inj v.choose_spec]

theorem register_outside (inj : Function.Injective addr)
    (good : ∀ i, P.Fits δ (addr i) (panel i)) {k : ι} (a : ∀ i, addr i ≠ k) :
    (register inj good).item k = none := by
  have w : ¬ ∃ i, addr i = k := by rintro ⟨i,rfl⟩; exact a i rfl
  change (if z : ∃ i, addr i = k then some (panel z.choose) else none) = _
  rw [dite_eq_right w]

#print axioms register_at
end Display
end Plan
end TriangleTree.Blade.Joint
