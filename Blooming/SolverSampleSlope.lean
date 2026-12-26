import SolverSampleGap

noncomputable section
namespace TriangleTree.FanSample
open SaddleKin Crossing
open scoped Classical
set_option maxHeartbeats 420000
set_option synthInstance.maxSize 512

open SaddleMount
open Book.Attach (tangent)
variable {r a t u : ℝ} {i j k : ℕ} {p q : Profile}

def chord (r : ℝ) (j : ℕ) (p : Profile) := tangent r j + r^20*p.slope

def secant (d : Side) (x y : V) := (d.base y.z - d.base x.z) / (d.Y y - d.Y x)

theorem slope_sign (d : Side) (x y : V) :
    (y.z-x.z)/(d.Y y-d.Y x) = d.base (secant d x y) := by
  cases d
  · rfl
  · simp only [secant,Side.base,← neg_div]
    ring

theorem exact_line :
    height r i j p u - height r i j p t =
      chord r j p * (longitudinal r j u - longitudinal r j t) := by
  simp only [height,support,chord,longitudinal,Profile.height]
  ring

theorem secant_value (d : Side) :
    secant d (point d r i j a p t) (point d r i k a q u) =
      (height r i k q u - height r i j p t) /
        (longitudinal r k u - longitudinal r j t) := by
  unfold secant
  rw [along,along]
  cases d
  · rfl
  · simp only [Side.base,point,expose,signed,neg_neg]

theorem chord_secant (d : Side) (s : Pair.Small r) (f : Fits p) :
    secant d (point d r i j a p p.low) (point d r i j a p p.high) = chord r j p := by
  have b := (div_pos (pow_pos s.pos 24) (by norm_num : (0:ℝ)<16)).trans_le (width s f j)
  rw [secant_value,exact_line,mul_div_cancel_right₀ _ b.ne']

theorem near_tangent (s : Pair.Small r) (f : Fits p) (j : ℕ) :
    |chord r j p - tangent r j| ≤ r^20/4 := by
  have b := mul_le_mul_of_nonneg_left f.slope (pow_nonneg s.pos.le 20)
  rw [chord,add_sub_cancel_left,abs_mul,abs_of_pos (pow_pos s.pos 20)]
  linarith only [b]

theorem within_scale {n : ℕ} (s : FreeNet.Distributed.Twelve.Space r n) (f : Fits p)
    (z : j < n) : |chord r j p| ≤ 3*r^19 := by
  have c : |tangent r j| ≤ 2*r^19 :=
    GuardChord.tangent_bound s.toSmall (Book.Attach.bounds s z)
  have b := abs_add_le (chord r j p - tangent r j) (tangent r j)
  rw [sub_add_cancel] at b
  linarith only [b,c,near_tangent s.toSmall f j,s.mono (by decide : 19 ≤ 20),pow_pos s.pos 19]

#print axioms chord_secant
#print axioms within_scale

end TriangleTree.FanSample
