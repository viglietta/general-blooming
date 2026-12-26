import StripPositiveSchedule

noncomputable section
namespace SaddleMount.Strip.Positive
open SaddleKin SaddleMount.DividerPose
open scoped Classical
set_option maxHeartbeats 420000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 100000
open FreeNet.Distributed FreeNet.Distributed.Twelve
open SaddleShell (Point UnitRange sqDist)
open SaddleShell.DividerMotion (Initial Active Joint Shallow Tree Plate)
open Real
variable {n : ℕ} {I : SingleCut.Instance n} {r D ε M μ t η u : ℝ}
    {Z : Scheme I} {S : Scale I r D}

theorem arc_lower {x : ℝ} (p : 0 ≤ x) (u : x ≤ π/2) : x ≤ 4*sin x := by
  have a : 0 ≤ x/2 := by positivity
  have v := abs_sin_sub_le_abs_sin_pow_three (show |x/2| ≤ 1 by
    rw [abs_of_nonneg a]
    linarith only [u,pi_le_four])
  have t := sin_nonneg_of_nonneg_of_le_pi a (by linarith only [u,pi_pos])
  rw [abs_of_nonneg t] at v
  have h := (neg_le_abs _).trans
    (v.trans (pow_le_of_le_one t (sin_le_one _) (by decide)))
  have z := sin_le_sin_of_le_of_le_pi_div_two (by linarith only [pi_pos,a] : -(π/2) ≤ x/2)
    u (by linarith only [p])
  linarith only [h,z]

theorem arc_abs {x : ℝ} (l : -(π/2) ≤ x) (h : x ≤ π/2) : |x| ≤ 4*|sin x| := by
  rcases le_total 0 x with t|t
  · rw [abs_of_nonneg t]
    exact (arc_lower t h).trans (mul_le_mul_of_nonneg_left (le_abs_self _) (by norm_num))
  have z := arc_lower (neg_nonneg.mpr t) (by linarith only [l])
  rw [sin_neg] at z
  rw [abs_of_nonpos t]
  linarith only [z,neg_le_abs (sin x)]

theorem middle_sin {x : ℝ} (a : π/6 ≤ x) (b : x ≤ 5*π/6) :
    1/2 ≤ sin x := by
  rw [←sin_pi_div_six]
  rcases le_total x (π/2) with h|h
  · exact sin_le_sin_of_le_of_le_pi_div_two (by linarith only [pi_pos]) h a
  rw [←sin_pi_sub x]
  exact sin_le_sin_of_le_of_le_pi_div_two (by linarith only [pi_pos]) (by linarith only [h])
    (by linarith only [b])

theorem arc_change {x y : ℝ} (a : x ∈ Set.Icc (0:ℝ) π) (b : y ∈ Set.Icc (π/3) (2*π/3)) :
    |x-y| ≤ 8*|cos x-cos y| := by
  obtain ⟨p,q⟩ := a
  obtain ⟨l,h⟩ := b
  have s := (middle_sin (x:=(x+y)/2) (by linarith only [p,l]) (by linarith only [q,h])).trans
    (le_abs_self _)
  have z := arc_abs (x:=(x-y)/2) (by linarith only [p,h,pi_pos]) (by linarith only [q,l,pi_pos])
  rw [abs_div] at z
  rw [cos_sub_cos,abs_mul,abs_mul]
  norm_num at z ⊢
  linarith only [z,mul_le_mul_of_nonneg_right s (abs_nonneg (sin ((x-y)/2)))]

theorem margin {d : Side} {R : Rail r} {q : ℝ} (H : Front.Sound d R)
    (e : 2*|q| ≤ r^10) : Front.inclination d R q ∈ Set.Icc (11*π/24) (13*π/24) := by
  have k := H.plate.small
  obtain ⟨h,g⟩ := H.norm
  have hd := sq_sqrt (zero_le_one.trans h)
  have ha := sqrt_nonneg (sq (Front.axis d R))
  have hl : 1 ≤ √(sq (Front.axis d R)) := by nlinarith
  have hu : √(sq (Front.axis d R)) ≤ 2 := by nlinarith
  have a : |√(sq (Front.axis d R))*q| ≤ 1/50 := by
    rw [abs_mul,abs_of_nonneg ha]
    nlinarith [abs_nonneg q]
  have b : |Front.rate d R / √(sq (Front.axis d R))| ≤ 1/50 := by
    rw [abs_div,abs_of_nonneg ha,div_le_iff₀ (by linarith)]
    linarith [H.rate_bound]
  have m := abs_le.mp (small_atan a)
  have g' := abs_le.mp (small_atan b)
  unfold Front.inclination angle
  constructor <;> linarith only [m,g',pi_pos]

theorem home_margin (Z : Scheme I) (S : Scale I r D) (b : Blade I) :
    Z.angle S 0 (homeAt I r) (.inr b) ∈ Set.Icc (11*π/24) (13*π/24) := by
  rcases b with l|k
  · exact margin (Front.soundL Z S l) (Front.small_dial S.left.toSmall (Front.home_clear I) (.inl l))
  exact margin (Front.soundR Z S k) (Front.small_dial S.left.toSmall (Front.home_clear I) (.inr k))

theorem tilt_close {x y δ : ℝ} (a : x ∈ Set.Icc (0:ℝ) π) (b : y ∈ Set.Icc (11*π/24) (13*π/24))
    (s : δ ≤ 1/1024) (e : |cos x-cos y| ≤ 2*δ) :
    x ∈ Set.Icc (4*π/9) (5*π/9) ∧ |x-y| ≤ 16*δ := by
  have u := arc_change a (y:=y) ⟨by linarith only [b.1,pi_pos],by linarith only [b.2,pi_pos]⟩
  have v : |x-y| ≤ 16*δ := by linarith only [u,e]
  exact ⟨⟨by linarith only [(abs_le.mp v).1,b.1,s,two_le_pi],
    by linarith only [(abs_le.mp v).2,b.2,s,two_le_pi]⟩,v⟩

#print axioms tilt_close
#print axioms home_margin
end SaddleMount.Strip.Positive
end
