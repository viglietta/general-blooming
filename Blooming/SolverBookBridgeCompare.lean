import ShellDock

noncomputable section
namespace TriangleTree.Book.BridgeMotion
open SaddleShell Set Real
open scoped Classical
set_option maxHeartbeats 210000
set_option synthInstance.maxSize 512
variable {S t x d p u : ℝ}

private theorem span_near (h : 0 < S) (t : ℝ) :
    (spanLen S t-S)^2 ≤ t^2 := by
  have z : 0 ≤ spanLen S t := Real.sqrt_nonneg _
  have e : spanLen S t ^ 2 = S^2+t^2 := Real.sq_sqrt (by positivity)
  have l : S ≤ spanLen S t := le_of_sq_le_sq (by rw [e]; exact le_add_of_nonneg_right (sq_nonneg _)) z
  linarith only [e,mul_le_mul_of_nonneg_left l h.le]

theorem descends (h : 0 < S) (k : 0 < t) (v : u ∈ Icc (1:ℝ) 2)
    (x : ℝ) {r : ℝ} (e : 0 ≤ r) :
    (x-r)^2 ≤ 2 * dist2 (x,0) (ray 0 0 (γ S t u) r) := by
  let w := γ S t u
  have a := second_range h k v
  have b : 0 ≤ cos w :=
    cos_nonneg_of_mem_Icc ⟨by linarith only [show 0 ≤ w from a.1,pi_pos],
      a.2.trans (tilt_bounds h k).2.le⟩
  have y : dist2 (x,0) (ray 0 0 w r) = x^2 + r^2 - 2*x*r*cos w := by
    simp only [dist2,ray]
    linear_combination r^2 * sin_sq_add_cos_sq w
  change (x-r)^2 ≤ 2 * dist2 (x,0) (ray 0 0 w r)
  rw [y]
  rcases le_total 0 x with l|l
  · linarith only [mul_le_mul_of_nonneg_left (cos_le_one w) (mul_nonneg l e),sq_nonneg (x-r)]
  linarith only [mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg l e) b,
    sq_nonneg (x+r)]

theorem lifts (h : 0 < S) (k : 0 < t) (v : u ∈ Icc (0:ℝ) 1) (x : ℝ) (e : 0 ≤ d) :
    min (dist2 (x,0) (S-d,t)) ((x-(spanLen S t+d))^2) ≤
      2 * dist2 (x,0) (release S t (β S t u) d) := by
  let w := β S t u
  have b : 0 ≤ sin w := sin_nonneg_of_nonneg_of_le_pi (first_range h k v).1 (by
    have m : w ≤ π - tilt S t := (first_range h k v).2
    linarith only [m,(tilt_bounds h k).1])
  let a := (x-S)^2 + t^2 + d^2 + 2*(x-S)*d*cos w + 2*t*d*sin w
  have z : dist2 (x,0) (release S t (β S t u) d) = a := by
    rw [release_formula]
    change (x-(S-d*cos w))^2 + (0-(t+d*sin w))^2 = _
    unfold a
    linear_combination d^2 * sin_sq_add_cos_sq w
  rw [z]
  have j := mul_nonneg (mul_nonneg k.le e) b
  rcases le_total x S with l|l
  · apply min_le_of_left_le
    have t₁ := mul_le_mul_of_nonpos_left (cos_le_one w)
      (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr l) e)
    change (x-(S-d))^2 + (0-t)^2 ≤ 2*a
    unfold a
    linarith only [sq_nonneg (x-(S-d)),sq_nonneg t,t₁,j]
  apply min_le_of_right_le
  have t₂ := mul_le_mul_of_nonneg_left (neg_one_le_cos w)
    (mul_nonneg (sub_nonneg.mpr l) e)
  unfold a
  linarith only [sq_nonneg ((x-S-d)+(spanLen S t-S)),span_near h t,t₂,j]

theorem across (h : 0 < S) (k : 0 < t) (v : u ∈ Icc (0:ℝ) 2) (x : ℝ) (e : 0 ≤ d) :
    min (dist2 (x,0) (S-d,t)) ((x-(spanLen S t+d))^2) ≤
      2 * dist2 (x,0) (rearPath S t d u) := by
  unfold rearPath
  split
  · rename_i m
    exact lifts h k ⟨v.1,m⟩ x e
  next m =>
    exact min_le_of_right_le (descends h k ⟨le_of_not_ge m,v.2⟩ x
      (show 0 ≤ spanLen S t + d by unfold spanLen; positivity))

theorem slope_back (h : 0 < S) (k : 0 < t) (v : u ∈ Icc (0:ℝ) 1) (e : 0 ≤ d) (f : p ≤ 1) :
    dist2 (p*S,p*t) (S-d,t) ≤ dist2 (p*S,p*t) (release S t (β S t u) d) := by
  let w := β S t u
  have b : 0 ≤ sin w := sin_nonneg_of_nonneg_of_le_pi (first_range h k v).1 (by
    have m : w ≤ π - tilt S t := (first_range h k v).2
    linarith only [m,(tilt_bounds h k).1])
  have z := mul_nonneg (sub_nonneg.mpr f) e
  have m := mul_nonneg (mul_nonneg z k.le) b
  have a := mul_le_mul_of_nonneg_left (cos_le_one w) (mul_nonneg z h.le)
  rw [release_formula]
  change (p*S-(S-d))^2 + (p*t-t)^2 ≤ (p*S-(S-d*cos w))^2 + (p*t-(t+d*sin w))^2
  have y := congrArg (fun q : ℝ => d^2*q) (sin_sq_add_cos_sq w)
  linarith only [y,m,a]

#print axioms across
#print axioms slope_back
end TriangleTree.Book.BridgeMotion
