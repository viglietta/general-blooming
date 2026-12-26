import SolverBookHingeTurn
import DividerSpineAxis

noncomputable section
namespace TriangleTree.Book.Jacket.HingeTurn
open SaddleShell Real
open scoped Classical
set_option maxHeartbeats 210000
set_option synthInstance.maxSize 512

variable {a b c d x y r w z s φ D t : ℝ} {P Q X Y : Point}

variable {μ ψ : ℝ}

theorem Valid.extend (h : Valid D t φ) (d : 0 < D) (u : 0 ≤ φ)
    (v : φ ≤ ψ) (w : ψ ≤ π) : Valid D t ψ := by
  have a := u.trans v
  have m := sin_nonneg_of_mem_Icc (show ψ ∈ Set.Icc (0:ℝ) π from ⟨a,w⟩)
  refine ⟨h.depth,m,?_⟩
  rcases le_or_gt ψ (π/2) with e|e
  · have b := cos_le_cos_of_nonneg_of_le_pi u w v
    have c := sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) e v
    linarith only [h.margin,mul_le_mul_of_nonneg_left b h.depth.le,
      mul_le_mul_of_nonneg_left c d.le]
  have n := cos_lt_cos_of_nonneg_of_le_pi (by positivity) w e
  rw [cos_pi_div_two] at n
  exact sub_pos.mpr ((mul_neg_of_pos_of_neg h.depth n).trans_le (mul_nonneg d.le m))

theorem open_spine (h : Aperture μ φ) (u : 0 ≤ φ) (v : φ ≤ ψ) (w : ψ ≤ π) :
    Valid (offset μ φ) (thickness μ) ψ := by
  have t : 0 < thickness μ := sq_pos_of_pos (pow_pos h.small.1 _)
  have s : 0 < offset μ φ := lt_trans (by positivity) h.lower
  apply Valid.extend _ s u v w
  exact ⟨t,h.small.1.le.trans h.sine,lt_of_lt_of_eq t (congrArg Prod.snd h.aligned).symm⟩

open FreeNet.Distributed.Twelve

theorem open_blade (h : Aperture μ φ) {d : SaddleKin.Side} {R : Rail r} (H : Front.Sound d R)
    (u : -(r^10) ≤ 2*x) (v : x ≤ Front.flat d R) :
    Valid (offset μ φ) (thickness μ) (Front.inclination d R x) := by
  have a := H.initial (q:=-r^10/2) (by
    rw [abs_div,abs_neg,abs_of_nonneg (pow_nonneg H.pos.le 10)]
    norm_num; linarith)
  have t : 0 < thickness μ := sq_pos_of_pos (pow_pos h.small.1 _)
  have s : 0 < offset μ φ := lt_trans (by positivity) h.lower
  have m : Monotone (Front.inclination d R) := SaddleKin.angle_mono _ _
  apply Valid.extend _ s (le_trans (by positivity) a.1)
    (m (by linarith only [u])) ((m v).trans_eq H.flat_angle)
  have l := initial_section a
  refine ⟨t,(by norm_num : (0:ℝ) ≤ 98/100).trans l.2.2,?_⟩
  linarith only [t,h.lower,mul_le_mul_of_nonneg_left l.2.2 s.le,
    mul_le_mul_of_nonneg_left l.2.1 t.le]

#print axioms open_spine
#print axioms open_blade
end TriangleTree.Book.Jacket.HingeTurn
