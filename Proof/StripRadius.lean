import StripSeed
import ShellLayers

noncomputable section
namespace SaddleMount.Strip
open ExplicitNormal EffectivePlane

def radius (a c : Plane) : ℝ := Real.sqrt (len (lift (tangent a c).1))
def advance (τ ρ : ℝ) := τ * (ρ^2-1/4) / ρ
def shift (a c : Plane) (τ : ℝ) := advance τ (radius a c)

theorem radius_sq (a c : Plane) : radius a c ^ 2 = (dot (tangent a c).1 (tangent a c).1 : ℝ) :=
  (Real.sq_sqrt (nonneg _)).trans (lift_len _)

theorem width_identity {ρ τ : ℝ} (h : 0 < ρ) (t : 0 < τ) :
    SaddleShell.spanLen (advance τ ρ) τ = τ * (ρ^2+1/4) / ρ := by
  have e : advance τ ρ ^ 2 + τ^2 = (τ * (ρ^2+1/4) / ρ)^2 := by
    unfold advance
    field_simp
    ring
  rw [SaddleShell.spanLen,e,Real.sqrt_sq (by positivity)]

theorem excess_identity {ρ τ : ℝ} (h : 0 < ρ) (t : 0 < τ) :
    SaddleShell.spanLen (advance τ ρ) τ - advance τ ρ = τ / (2 * ρ) := by
  rw [width_identity h t,advance]
  ring

variable {a n : Plane} {r : ℚ}

theorem fresh_radius (hr : 2 ≤ r) (ha : dot a.1 a.1 = 1) (hn : dot n.1 n.1 = 1)
    (hp : dot n.1 a.1 = 0) : radius a (fresh r a n) = (r:ℝ)/2 := by
  have t : (2:ℝ) ≤ r := by exact_mod_cast hr
  rw [radius,fresh_tangent r ha hn hp,Prod.smul_fst,lift_len,dot_scale,
    dot_comm n.1,dot_scale,hn,mul_one,← sq]
  push_cast
  exact Real.sqrt_sq (by linarith)

theorem advance_span (hr : 2 ≤ r) : advance ((span r:ℝ)^2) ((r:ℝ)/2) = span r := by
  have t : (2:ℝ) ≤ r := by exact_mod_cast hr
  have h : (span r:ℝ) * (((r:ℝ)/2)^2-1/4) = (r:ℝ)/2 := by
    have z := congrArg (fun w : ℚ => (w:ℝ)) (span_identity hr)
    simpa using z
  rw [advance,sq,mul_assoc,h,mul_div_cancel_right₀ _ (by linarith : (r:ℝ)/2 ≠ 0)]

theorem fresh_width (hr : 2 ≤ r) (ha : dot a.1 a.1 = 1) (hn : dot n.1 n.1 = 1)
    (hp : dot n.1 a.1 = 0) : shift a (fresh r a n) ((span r:ℝ)^2) = span r := by
  rw [shift,fresh_radius hr ha hn hp,advance_span hr]

theorem parallel_length (bs : List Plane) {ε : ℚ} (ha : dot a.1 a.1 = 1)
    (h : bends ε bs a) (v : V) :
    dot (parallel bs a v) (parallel bs a v) = dot v v := by
  induction bs generalizing a v with
  | nil => rfl
  | cons b bs ih =>
    obtain ⟨hb,ne,_,rest⟩ := h
    rw [parallel,ih hb rest,rotate_inner (unit_ne ha) (sum_ne ne)]

theorem length_close {x y : R} {ρ u E : ℝ} (hE : 0 ≤ E) (hp : 0 ≤ ρ) (hu : 0 < u)
    (hx : len x = ρ^2) (hy : len y = u^2) (hd : err x y ≤ E^2) :
    |ρ-u| ≤ E := by
  have l := nonneg (u • x - ρ • y)
  have e : len (u • x - ρ • y) = u^2 * len x + ρ^2 * len y -
      2*u*ρ*inner x y := by simp [len,inner]; ring
  have f : err x y = len x + len y - 2*inner x y := by simp [err,len,inner]; ring
  rw [e,hx,hy] at l
  rw [f,hx,hy] at hd
  have bd : inner x y ≤ u*ρ := by
    rcases hp.eq_or_lt with h|h
    · rw [← h] at hx ⊢
      have h0 : x = 0 := by
        simp only [len,inner] at hx
        ext <;> simp only [Prod.fst_zero,Prod.snd_zero] <;>
          nlinarith [sq_nonneg x.1,sq_nonneg x.2.1,sq_nonneg x.2.2]
      simp [h0,inner]
    apply le_of_mul_le_mul_left _ (mul_pos hu h)
    linarith only [l]
  apply le_of_sq_le_sq _ hE
  rw [sq_abs]
  linarith only [hd,bd]

theorem path_radius (bs : List Plane) {ε : ℚ} (hr : 2 ≤ r)
    (ha : dot a.1 a.1 = 1) (hn : dot n.1 n.1 = 1) (hp : dot n.1 a.1 = 0)
    (h : bends ε bs a) {E : ℚ} (hE : 0 ≤ E) (drift : (bs.length:ℚ)^2 * ε ≤ E^2) :
    |radius (last bs a) (path bs a (fresh r a n)) - (r:ℝ)/2| ≤ E := by
  have t : (2:ℝ) ≤ r := by exact_mod_cast hr
  have k := (path_error bs ha (fresh_unit r ha hn hp) (fresh_ne r ha hn hp) h).2.2.trans drift
  apply length_close (by exact_mod_cast hE) (Real.sqrt_nonneg _) (by linarith)
    (x:=lift (tangent (last bs a) (path bs a (fresh r a n))).1)
    (y:=lift (parallel bs a (tangent a (fresh r a n)).1))
  · exact (Real.sq_sqrt (nonneg _)).symm
  · rw [lift_len,parallel_length bs ha h,← radius_sq,fresh_radius hr ha hn hp]
  · rw [lift_err]
    exact_mod_cast k

theorem advance_bounds {ρ τ : ℝ} (h : 1 ≤ ρ) (t : 0 < τ) :
    τ * (ρ-1/4) ≤ advance τ ρ ∧ advance τ ρ ≤ τ * ρ := by
  have u : 0 < ρ := by linarith
  rw [advance,le_div_iff₀ u,div_le_iff₀ u]
  constructor <;> nlinarith only [t,mul_le_mul_of_nonneg_left h t.le]

theorem advance_close {ρ d τ E : ℝ} (h : |ρ-d| ≤ E) (hd : 1+E ≤ d) (t : 0 < τ) :
    |advance τ ρ - advance τ d| ≤ (E+1/4)*τ := by
  have hE := (abs_nonneg _).trans h
  obtain ⟨lo,hi⟩ := abs_le.mp h
  obtain ⟨u,v⟩ := advance_bounds (by linarith : 1 ≤ ρ) t
  obtain ⟨w,x⟩ := advance_bounds (by linarith : 1 ≤ d) t
  rw [abs_le]
  constructor <;> linarith only [u,v,w,x,mul_le_mul_of_nonneg_left lo t.le,
    mul_le_mul_of_nonneg_left hi t.le,t]

theorem path_shift (bs : List Plane) {ε : ℚ}
    (ha : dot a.1 a.1 = 1) (hn : dot n.1 n.1 = 1) (hp : dot n.1 a.1 = 0)
    (h : bends ε bs a) {E : ℚ} (hE : 0 ≤ E) (drift : (bs.length:ℚ)^2 * ε ≤ E^2)
    (hr : 2+2*E ≤ r) :
    let S := (span r:ℝ)
    |shift (last bs a) (path bs a (fresh r a n)) (S^2) - S| ≤ ((E:ℝ)+1/4)*S^2 := by
  have hr' : 2 ≤ r := by linarith
  have t : 2 + 2*(E:ℝ) ≤ r := by exact_mod_cast hr
  have u : (0:ℝ) < span r := by exact_mod_cast span_pos hr'
  have k := advance_close (path_radius bs hr' ha hn hp h hE drift)
    (by linarith) (sq_pos_of_pos u)
  rw [advance_span hr'] at k
  exact k

theorem path_small (bs : List Plane) {ε : ℚ}
    (ha : dot a.1 a.1 = 1) (hn : dot n.1 n.1 = 1) (hp : dot n.1 a.1 = 0)
    (h : bends ε bs a) {E : ℚ} (hE : 0 ≤ E) (drift : (bs.length:ℚ)^2 * ε ≤ E^2)
    (hr : 8*(E+1) ≤ r) :
    let S := (span r:ℝ)
    let z := shift (last bs a) (path bs a (fresh r a n)) (S^2)
    S/2 < z ∧ z < 3*S/2 := by
  have hr' : 2 ≤ r := by linarith
  have k : (E+1/4) * span r < 1/2 := by
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left (span_bounds hr').2
      (by positivity : 0 ≤ E+1/4))
    rw [← mul_div_assoc,div_lt_iff₀ (by linarith : 0 < r)]
    linarith
  have kr : ((E:ℝ)+1/4) * span r < 1/2 := by
    have w := Rat.cast_lt (K:=ℝ) |>.mpr k
    push_cast at w
    exact w
  have z := abs_le.mp (path_shift (r:=r) bs ha hn hp h hE drift (by linarith))
  have u : (0:ℝ) < span r := by exact_mod_cast span_pos hr'
  dsimp only
  constructor <;> linarith only [z,mul_lt_mul_of_pos_right kr u]

#print axioms path_small
#print axioms path_shift
#print axioms fresh_width
#print axioms path_radius

end SaddleMount.Strip
end
