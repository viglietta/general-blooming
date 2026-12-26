import SolverBookHingeSpaced

noncomputable section
namespace TriangleTree.Book.Jacket.HingeTurn
open SaddleShell Real
open scoped Classical
set_option maxHeartbeats 210000
set_option synthInstance.maxSize 512

variable {a b c d x y r w z s φ D t : ℝ} {P Q X Y : Point}

open Joint (tip)
variable {n m : ℕ} {μ p ψ : ℝ} {A : Profile n μ} {C : Profile m μ}
  {i : Fin (n+1)} {j : Fin (m+1)} {k rev : Bool}
  {E G F B : Placement} {H J : Side}
open Blade (source source_spec source_cancel)

open Joint (mouth)
open scoped Classical

theorem mouth_bound {ι : Type} {K : ι → Side} {i j : ι}
    (H : Panel K μ) (Y : Corner K μ i j) (v : p ∈ UnitRange) :
    sqDist (mouth Y p (thickness μ)) (mouth Y 0 (thickness μ)) ≤
      (10*SaddleShell.radius μ)^2 := by
  have l : thickness μ ≤ SaddleShell.radius μ/2 :=
    (SaddleShell.thickness H.small (le_mul_of_one_le_left (sq_nonneg _)
      (le_add_of_nonneg_right (by positivity)))).le
  have w : 0 < thickness μ := sq_pos_of_pos (pow_pos H.small.1 _)
  have u := SaddleShell.radius_pos H.small.1
  obtain ⟨a,b⟩ := H.corner_travel Y v
  unfold mouth
  rw [zero_mul]
  apply Panel.tube_square u
  · linarith only [a,u]
  · linarith only [b,u]
  rw [abs_of_nonneg (mul_nonneg v.1 w.le)]
  linarith only [l,u,mul_le_of_le_one_left w.le v.2]

theorem end_bound (E : Placement) (A : Profile n μ) (i : Fin (n+1)) (b : Bool)
    (v : p ∈ UnitRange) :
    dist (E.f (tip A i b p)) (E.f (tip A i b 0)) ≤ 10*SaddleShell.radius μ := by
  apply le_of_sq_le_sq _ (by have := SaddleShell.radius_pos A.F.small.1; positivity)
  refine (sq_lower _ _).trans ?_
  rw [E.rigid]
  cases b
  · rw [Joint.near,Joint.near]
    exact mouth_bound A.F _ v
  rw [Joint.far,Joint.far]
  exact mouth_bound A.F _ v

def Budgeted (μ c : ℝ) (E F : Placement) :=
  ∀ P, dist (E.f P) (F.f P) ≤ c*SaddleShell.radius μ

theorem unshifted : Budgeted μ 0 E E := by
  intro P
  rw [dist_self,zero_mul]

theorem Budgeted.step (d : Budgeted μ c E F) (a : aligned A C i j rev F B)
    (v : p ∈ UnitRange) : Budgeted μ (c+20) (rear A C i j rev E B p) B := by
  let u := xor rev false
  let P := tip A i u p
  let Q := tip C j false p
  intro X
  have z : dist ((rear A C i j rev E B p).f X) (B.f X) = dist (E.f P) (B.f Q) := by
    rw [dist_eq_norm,dist_eq_norm]
    congr 1
    change E.f P + (B.f X-B.f Q) - B.f X = _
    abel
  rw [z]
  have e := end_bound F A i u v
  have m : F.f (tip A i u 0) = B.f (tip C j false 0) := a false
  rw [m] at e
  have f := end_bound B C j false v
  rw [dist_comm] at f
  linarith only [e,f,d P,dist_triangle (E.f P) (F.f P) (B.f Q),
    dist_triangle (F.f P) (B.f (tip C j false 0)) (B.f Q)]

#print axioms Budgeted.step
end TriangleTree.Book.Jacket.HingeTurn
