import SolverSampleShellProjection
import SolverSampleShellPrice

noncomputable section
namespace TriangleTree.Book.Jacket
open SaddleShell
open scoped Classical
set_option maxHeartbeats 400000

variable {ι κ : Type*} {L : ι → Side} {K : κ → Side}
  {μ t τ φ D : ℝ} {P Q : Point} {i j : ι} {k : κ} {I H : Side} {b : Bool}

open Set

theorem short_push {u : ℝ} (a : 0 < I.shift) (w : 0 < t) (x : P.2.2 ∈ Icc (0:ℝ) 1)
    (v : u ∈ Icc (0:ℝ) 1) :
    sqDist (pose I t (1-u) P) (placed t P) ≤ (2*t)^2 := by
  have z : 1-u ∈ Icc (0:ℝ) 1 := ⟨sub_nonneg.mpr v.2,sub_le_self _ v.1⟩
  have g := pow_le_pow_left₀ (SaddleShell.gain_nonneg a t z) (Panel.gain_le_thickness a w z) 2
  have r := pow_le_pow_left₀ (mul_nonneg w.le v.1) (mul_le_of_le_one_right w.le v.2) 2
  rw [travel_sq]
  apply le_trans (mul_le_of_le_one_left (by positivity) (pow_le_one₀ x.1 x.2))
  linarith only [g,r,sq_nonneg t]

theorem Part.travel {u : ℝ} {m : Slot ι} {B : Option ι}
    (p : Part L B μ P m) (a : 0 < μ) (E : Placement) (w : 0 < t)
    (v : u ∈ Icc (0:ℝ) 1) :
    dist (E.f (trace L t P m (1-u))) (E.f (placed t P)) ≤ 2*t := by
  apply le_of_sq_le_sq _ (by positivity)
  refine (sq_lower _ _).trans ?_
  rw [E.rigid]
  rcases m with _|⟨b,i⟩
  · simpa [trace,sqDist] using (sq_nonneg (2*t))
  rw [← cross_dist b t,trace,swing_face,cross_place]
  exact short_push (p.pos a) w (cross_cell b p.cell).1 v

namespace Mounted
open Polygon
variable {n : ℕ} {A : Mounted n} {s : Fin (n+1) → ℝ}
  {x : A.shape.Fits μ} {h : Bounded μ s}
  {B : Option (Fin (n+1))} {m : Slot (Fin (n+1))}

theorem swing_tube {u : ℝ} (p : Part (A.add x s h).K B μ P m)
    (v : u ∈ Icc (0:ℝ) 1) :
    ∃ Q ∈ A.sheet,
      dist (A.E.f (trace (A.add x s h).K (thickness μ) P m (1-u))) Q ≤ 11*SaddleShell.radius μ := by
  obtain ⟨Q,w,r⟩ := A.tube (s:=s) (x:=x) (h:=h)
    (show Block.physical (A.add x s h) P ∈ Block.solid (A.add x s h) from ⟨P,p.cell,rfl⟩)
  have l : thickness μ ≤ SaddleShell.radius μ/2 :=
    (SaddleShell.thickness x.small (le_mul_of_one_le_left (sq_nonneg _)
      (le_add_of_nonneg_right (by positivity)))).le
  refine ⟨Q,w,le_trans (dist_triangle _ _ _) (le_trans
    (add_le_add (p.travel x.small.1 A.E (A.add x s h).positive v) r) ?_)⟩
  linarith only [l]

#print axioms Part.travel
#print axioms swing_tube
end Mounted
end TriangleTree.Book.Jacket
