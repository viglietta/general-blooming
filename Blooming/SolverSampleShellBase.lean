import SolverSampleShellSpeed

noncomputable section
namespace TriangleTree.Book.Jacket
open SaddleShell
open scoped Classical
set_option maxHeartbeats 400000

variable {ι κ : Type*} {L : ι → Side} {K : κ → Side}
  {μ t τ φ D : ℝ} {P Q : Point} {i j : ι} {k : κ} {I H : Side} {b : Bool}

theorem upper_gap (m : RimAt L i P) (z : Q.2.2 = 1)
    (d : 0 < t) (v : τ ∈ Set.Icc (0:ℝ) 1) :
    t*(1-τ) ≤ dist (pose (L i) t τ P) (placed t Q) := by
  rw [dist_comm]
  refine le_trans ?_ (depth_le _ _)
  change _ ≤ Q.2.2*t - P.2.2*τ*t
  rw [z]
  have x : P.2.2 ≤ 1 := m.1.1.2
  linarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right x v.1) d.le]

theorem lower_gap (m : RimAt L i P) (n : Q ∈ cell L) (z : Q.2.2 = 0)
    (a : 0 < (L i).shift) (t : ℝ) (v : τ ∈ Set.Icc (0:ℝ) 1) :
    (L i).shift/2 * P.2.2 * (1-τ) ≤ dist (pose (L i) t τ P) (placed t Q) := by
  have l := line_le (L i) (pose (L i) t τ P) (placed t Q)
  rw [m.gain_line,show line (L i) (placed t Q) = line (L i) Q from rfl] at l
  have w := other n i
  rw [z,mul_zero] at w
  have p : 0 ≤ P.2.2 := m.1.1.1
  linarith only [w,l,mul_nonneg p (gain_nonneg a t v),mul_nonneg (mul_nonneg a.le p) v.1]

def baseRate (b : Bool) (I : Side) (t : ℝ) := min ((wall b I).shift/2) t

theorem base_pos (a : 0 < (wall b I).shift) (w : 0 < t) :
    0 < baseRate b I t := lt_min (by positivity) w

theorem base (m : RimAt L i P) (n : Q ∈ cell L)
    (z : Q.2.2 = 0 ∨ Q.2.2 = 1) (a : 0 < (wall b (L i)).shift)
    (w : 0 < t) (v : τ ∈ Set.Icc (0:ℝ) 1) :
    baseRate b (L i) t * (cross b 1 P).2.2 * (1-τ) ≤
      dist (swing b (L i) t τ P) (placed t Q) := by
  rw [← dist_cross b t,swing_face,cross_place]
  have h : (cross b 1 Q).2.2 = 0 ∨ (cross b 1 Q).2.2 = 1 := by
    cases b
    · exact z
    rcases z with e|e <;> simp [cross,e]
  have p : (cross b 1 P).2.2 ∈ Set.Icc (0:ℝ) 1 := (m.exchange b).1.1
  rcases h with h|h
  · exact le_trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (min_le_left _ _) p.1) (sub_nonneg.mpr v.2))
      (lower_gap (L:=orient b L) (i:=i) (m.exchange b) (cross_cell b n) h a t v)
  exact le_trans (mul_le_mul_of_nonneg_right
    ((mul_le_of_le_one_right (base_pos a w).le p.2).trans (min_le_right _ _))
    (sub_nonneg.mpr v.2)) (upper_gap (L:=orient b L) (i:=i) (m.exchange b) h w v)

theorem swing_fixed (z : (cross b 1 P).2.2 = 0) (I : Side) (t τ : ℝ) :
    swing b I t τ P = placed t P := by
  apply cross_inj b t
  rw [swing_face,cross_place]
  simp only [pose,push,placed,z,zero_mul,add_zero]

#print axioms base
#print axioms swing_fixed
end TriangleTree.Book.Jacket
