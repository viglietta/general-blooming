import SolverBookHingeLocal
import SolverBookHingeValid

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

theorem reserve (h : Aperture μ φ) :
    thickness μ ≤ 1 ∧ offset μ φ ≤ 1 := by
  have u : μ ≤ 1 := by linarith [h.small.2]
  have v : 0 < μ := h.small.1
  have e : μ^10 ≤ 1 := pow_le_one₀ v.le u
  refine ⟨pow_le_one₀ (by positivity) e,?_⟩
  linarith only [h.upper,u,mul_le_of_le_one_left v.le e]

def Strong (μ φ ψ : ℝ) := thickness μ/2 ≤ spread (offset μ φ) (thickness μ) ψ

theorem raise (h : Aperture μ φ) (y : 0 ≤ x)
    (v : x ≤ ψ) (w : ψ ≤ π) (e : Strong μ φ x) : Strong μ φ ψ := by
  have t : 0 < thickness μ := sq_pos_of_pos (pow_pos h.small.1 _)
  have s := h.range.1
  have m := sin_nonneg_of_nonneg_of_le_pi (y.trans v) w
  unfold Strong spread at *
  have a := cos_le_cos_of_nonneg_of_le_pi y w v
  rcases le_or_gt ψ (π/2) with u|u
  · have z := sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) u v
    linarith only [e,mul_le_mul_of_nonneg_left z s,mul_le_mul_of_nonneg_left a t.le]
  have b := cos_le_cos_of_nonneg_of_le_pi (by positivity) w u.le
  rw [cos_pi_div_two] at b
  have e : 1 ≤ sin ψ - cos ψ := by
    nlinarith only [sin_sq_add_cos_sq ψ,m,b,sin_le_one ψ,
      mul_nonneg m (sub_nonneg.mpr (sin_le_one ψ)),
      mul_nonpos_of_nonpos_of_nonneg b (sub_nonneg.mpr (neg_one_le_cos ψ))]
  linarith only [mul_le_mul_of_nonneg_left e t.le,
    mul_le_mul_of_nonneg_right h.lower.le m,mul_nonpos_of_nonneg_of_nonpos t.le b,t]

theorem spine_reserve (h : Aperture μ φ) (u : 0 ≤ φ) (v : φ ≤ ψ) (w : ψ ≤ π) :
    Strong μ φ ψ := by
  have t : 0 < thickness μ := sq_pos_of_pos (pow_pos h.small.1 _)
  apply raise h u v w
  exact le_trans (by linarith only [t] : thickness μ/2 ≤ thickness μ)
    (le_of_eq (congrArg Prod.snd h.aligned).symm)

open FreeNet.Distributed.Twelve

theorem blade_reserve (h : Aperture μ φ) {d : SaddleKin.Side} {R : Rail r} (H : Front.Sound d R)
    (u : -(r^10) ≤ 2*x) (v : x ≤ Front.flat d R) :
    Strong μ φ (Front.inclination d R x) := by
  have a := H.initial (q:=-r^10/2) (by
    rw [abs_div,abs_neg,abs_of_nonneg (pow_nonneg H.pos.le 10)]
    norm_num; linarith)
  have t : 0 < thickness μ := sq_pos_of_pos (pow_pos h.small.1 _)
  have m : Monotone (Front.inclination d R) := SaddleKin.angle_mono _ _
  apply raise h (le_trans (by positivity) a.1)
    (m (by linarith only [u])) ((m v).trans_eq H.flat_angle)
  have l := initial_section a
  unfold Strong spread
  linarith only [t,h.lower,mul_le_mul_of_nonneg_left l.2.2 h.range.1,
    mul_le_mul_of_nonneg_left l.2.1 t.le]

#print axioms spine_reserve
#print axioms blade_reserve
end TriangleTree.Book.Jacket.HingeTurn
