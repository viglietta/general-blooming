import SolverSampleShellBound

noncomputable section
namespace TriangleTree.Book.Jacket
open SaddleShell
open scoped Classical
set_option maxHeartbeats 400000

variable {ι κ : Type*} {L : ι → Side} {K : κ → Side}
  {μ t τ φ D : ℝ} {P Q : Point} {i j : ι} {k : κ} {I H : Side} {b : Bool}

def balance (I H : Side) (t τ : ℝ) (P : Point) :=
  t*(line I P - line H P) - (2-τ)*(I.shift-H.shift)*P.2.2

theorem balance_le (d : 0 < t) (g : H.shift < I.shift)
    (v : τ ∈ Set.Icc (0:ℝ) 1) (P Q : Point) :
    balance I H t τ P - balance I H t τ Q ≤
      (4*t+2*(I.shift-H.shift))*dist P Q := by
  have m := line_le I P Q
  have n := line_le H Q P
  rw [dist_comm] at n
  have z := depth_le Q P
  rw [dist_comm] at z
  let D := I.shift-H.shift
  have s : 0 < D := sub_pos.mpr g
  have e := mul_le_mul_of_nonneg_left z
    (show 0 ≤ (2-τ)*D by exact mul_nonneg (by linarith [v.2]) s.le)
  have w := mul_nonneg (mul_nonneg v.1 s.le) (show 0 ≤ dist P Q from dist_nonneg)
  unfold balance
  unfold D at e w
  linarith only [mul_le_mul_of_nonneg_left m d.le,mul_le_mul_of_nonneg_left n d.le,e,w]

theorem first (m : RimAt L i P) (j : ι) (d : 0 < t)
    (a : 0 < (L i).shift) (g : (L j).shift < (L i).shift)
    (v : τ ∈ Set.Icc (0:ℝ) 1) :
    0 ≤ balance (L i) (L j) t τ (swing false (L i) t τ P) := by
  have w : 0 ≤ P.2.2 := m.1.1.1

  have x := mul_nonneg (mul_nonneg (mul_nonneg d.le w) (gain_nonneg a t v))
    (sub_nonneg.mpr (cosine_le (L j) (L i)))
  have y := mul_nonneg (mul_nonneg (mul_nonneg d.le w) (sub_pos.mpr g).le)
    (sq_nonneg (1-τ))
  change 0 ≤ balance _ _ t τ (pose (L i) t τ P)
  unfold balance
  rw [m.gain_line,line_push]
  change 0 ≤ t * _ - _ * (P.2.2*τ*t)
  linarith only [x,y,mul_le_mul_of_nonneg_left (other m.1 j) d.le]

theorem second_line (H I : Side) (t τ : ℝ) (Q : Point) :
    line H (swing true I t τ Q) =
      line H Q + (1-Q.2.2)*gain (-I.shift) t τ * cosine H I :=
  excess_push _ _ _ _ _ _ _ _ _

theorem second (m : RimAt L j Q) (i : ι) (d : 0 < t)
    (a : (L j).shift < 0) (g : (L j).shift < (L i).shift)
    (v : τ ∈ Set.Icc (0:ℝ) 1) :
    balance (L i) (L j) t τ (swing true (L j) t τ Q) ≤
      -(t*((L i).shift-(L j).shift)*(1-τ)) := by
  have w : 0 ≤ 1-Q.2.2 := sub_nonneg.mpr m.1.1.2
  have x := mul_nonneg (mul_nonneg (mul_nonneg d.le w) (gain_nonneg (neg_pos.mpr a) t v))
    (sub_nonneg.mpr (cosine_le (L i) (L j)))
  have y := mul_nonneg (mul_nonneg (mul_nonneg d.le w) (sub_pos.mpr g).le)
    (sq_nonneg (1-τ))
  have e : cosine (L j) (L j) = 1 := by unfold cosine; linarith only [(L j).unit]

  unfold balance
  rw [second_line,second_line,m.own,e]
  change t * _ - _ * (t-(1-Q.2.2)*τ*t) ≤ _
  linarith only [x,y,mul_le_mul_of_nonneg_left (other m.1 i) d.le]

def mixedRate (I H : Side) (t : ℝ) :=
  t*(I.shift-H.shift)/(4*t+2*(I.shift-H.shift))

theorem mixed_pos (d : 0 < t) (g : H.shift < I.shift) :
    0 < mixedRate I H t := by
  have := sub_pos.mpr g
  unfold mixedRate
  positivity

theorem mixed (m : RimAt L i P) (n : RimAt L j Q)
    (d : 0 < t) (a : 0 < (L i).shift) (h : (L j).shift < 0)
    (v : τ ∈ Set.Icc (0:ℝ) 1) :
    mixedRate (L i) (L j) t * (1-τ) ≤
      dist (swing false (L i) t τ P) (swing true (L j) t τ Q) := by
  have g := h.trans a
  have r := sub_pos.mpr g
  rw [mixedRate,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  have l := first m j d a g v
  have z := second n i d h g v
  linarith only [l,z,balance_le d g v (swing false (L i) t τ P) (swing true (L j) t τ Q)]

#print axioms mixed
#print axioms mixed_pos
end TriangleTree.Book.Jacket
