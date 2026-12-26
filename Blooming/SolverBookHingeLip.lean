import SolverBookHingeRate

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

theorem gate_layer (r : H.shift = -sign k * D)
    (g : plane k H P = leaf D t ψ b s) :
    gate H t P = -s*spread D t ψ := by
  obtain ⟨u,v⟩ := Prod.mk.inj g
  unfold gate spread
  rw [r]
  linear_combination t*u - D*v

theorem lip (h : Aperture μ φ) (r : H.shift = -sign k * offset μ φ) :
    |H.shift|+2*thickness μ ≤ 3 := by
  rw [r,abs_mul,abs_of_nonneg h.range.1]
  have z : |-sign k| = 1 := by cases k <;> norm_num [sign]
  rw [z]
  linarith only [(reserve h).1,(reserve h).2]

theorem beam (g : Aperture μ φ) (u : Strong μ φ ψ)
    (e : H.shift = -sign k * offset μ φ) (w : 0 ≤ s)
    (h : 0 ≤ gate H (thickness μ) P)
    (p : plane k H Q = leaf (offset μ φ) (thickness μ) ψ b s)
    (F : Placement) :
    s * thickness μ ≤ 12 * dist (F.f P) (F.f Q) := by
  have f := gate_lip H (show 0 < thickness μ from sq_pos_of_pos (pow_pos g.small.1 _)) P Q
  rw [gate_layer e p] at f
  have a := mul_le_mul_of_nonneg_right (lip g e) (show 0 ≤ dist P Q from dist_nonneg)
  unfold Strong at u
  linarith only [f,a,h,closer F P Q,mul_le_mul_of_nonneg_left u w]

def foot (J : Side) (s : ℝ) (Q : Point) : Point :=
  (Q.1+s*J.a,Q.2.1+s*J.b,Q.2.2)

theorem project (v : plane k J Q = root D t (sign k*b) s) :
    line J (foot J s Q) = -sign k * D * b := by
  have h : line J (foot J s Q) = line J Q + s := by
    unfold line excess foot
    linear_combination s*J.unit
  rw [h]
  linarith only [(Prod.mk.inj v).1]

theorem near_axis (E : Placement) (J : Side) (Q : Point) (u : 0 ≤ s) :
    dist (E.f (foot J s Q)) (E.f Q) ≤ s := by
  apply le_of_sq_le_sq _ u
  refine (sq_lower _ _).trans ?_
  rw [E.rigid]
  simp only [sqDist,foot]
  exact le_of_eq (by linear_combination s^2*J.unit)

theorem distortion (A B : Placement) (P Q : Point) :
    dist (A.f P) (A.f Q) ≤ 2*dist (B.f P) (B.f Q) := by
  have u := sq_upper (B.f P) (B.f Q)
  rw [B.rigid,← A.rigid] at u
  exact le_of_sq_le_sq ((sq_lower _ _).trans u) (by positivity)

theorem restore_metric (A C F B : Placement)
    (e : ∀ X, F.f X = B.f (foot J s Q) → A.f X = C.f (foot J s Q)) (u : 0 ≤ s) :
    dist (A.f P) (C.f Q) ≤ 2*dist (F.f P) (B.f Q) + 3*s := by
  obtain ⟨X,t⟩ := F.onto (B.f (foot J s Q))
  have a := distortion A F P X
  rw [e X t,t] at a
  have c := near_axis C J Q u
  have d := near_axis B J Q u
  rw [dist_comm] at d
  linarith only [a,c,d,dist_triangle (A.f P) (C.f (foot J s Q)) (C.f Q),
    dist_triangle (F.f P) (B.f Q) (B.f (foot J s Q))]

#print axioms beam
#print axioms restore_metric
end TriangleTree.Book.Jacket.HingeTurn
