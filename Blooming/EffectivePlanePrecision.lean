import EffectivePlaneHeight

noncomputable section
namespace SaddleMount.EffectivePlane
open ExplicitNormal FreeNet.BitGrid

def step (b : ℕ) : ℝ := 1 / 2^b

theorem step_pos (b : ℕ) : 0 < step b := by
  unfold step
  positivity

theorem step_small (b : ℕ) : step b ≤ 1 := by
  unfold step
  exact div_le_self (by norm_num) (one_le_pow₀ (by norm_num))

theorem guard_bits (b : ℕ) :
    4 * step (b+4)^2 ≤ 1 ∧ 88 * step (b+4)^2 ≤ step b^2 := by
  have eq : step (b+4) = step b / 16 := by
    simp only [step,pow_add]
    ring
  rw [eq]
  have h := pow_le_pow_left₀ (step_pos b).le (step_small b) 2
  constructor <;> nlinarith [sq_nonneg (step b)]

theorem dyadic {x : ℝ} (b B : ℕ) (h : |x| ≤ 2^B) :
    ∃ r : ℚ, Height (B+b) r ∧ ((r:ℝ)-x)^2 ≤ step b^2 := by
  let D : ℝ := 2^b
  let a : ℤ := ⌊D*x⌋
  let r : ℚ := (a : ℚ) / 2^b
  have hd : 0 < D := by unfold D; positivity
  have hr : (r:ℝ) = (a:ℝ) / D := by simp [r,D]
  have eq : D * (r:ℝ) = (a:ℝ) := by rw [hr,mul_div_cancel₀ _ hd.ne']
  have left : (a:ℝ) ≤ D*x := Int.floor_le _
  have right : D*x < (a:ℝ)+1 := Int.lt_floor_add_one _
  have upper : a ≤ 2^(B+b) := by
    have le := left.trans (mul_le_mul_of_nonneg_left (abs_le.mp h).2 hd.le)
    rw [show D * 2^B = 2^(B+b) by unfold D; rw [mul_comm,←pow_add]] at le
    exact_mod_cast le
  have lower : -(2^(B+b)) ≤ a := by
    have le : -((2:ℝ)^(B+b)) ≤ D*x := by
      rw [pow_add,mul_comm,←mul_neg]
      exact mul_le_mul_of_nonneg_left (abs_le.mp h).1 hd.le
    exact Int.le_floor.mpr (by push_cast; exact le)
  refine ⟨r,⟨a,2^b,by positivity,abs_le.mpr ⟨lower,upper⟩,?_,?_⟩,?_⟩
  · rw [abs_of_pos (by positivity : (0:ℤ) < 2^b)]
    exact pow_le_pow_right₀ (by decide) (by omega)
  · push_cast
    exact eq
  · have ha : (r:ℝ) ≤ x := by rw [hr]; exact (div_le_iff₀' hd).mpr left
    have hb : x-(r:ℝ) ≤ step b := by
      apply le_of_mul_le_mul_left _ hd
      rw [mul_sub,eq,show D * step b = 1 by
        change D*(1/D) = 1
        rw [mul_div_cancel₀ _ hd.ne']]
      linarith
    rw [sub_sq_comm]
    exact pow_le_pow_left₀ (sub_nonneg.mpr ha) hb _

theorem approximate {u : R} (hu : len u = 1) (b : ℕ) :
    ∃ x : V, Bound b x ∧ err (lift x) u ≤ 3 * step b^2 := by
  simp only [len,inner] at hu
  have a : |u.1| ≤ 2^0 := by rw [pow_zero,abs_le]; constructor <;> nlinarith [sq_nonneg u.2.1,sq_nonneg u.2.2]
  have c : |u.2.1| ≤ 2^0 := by rw [pow_zero,abs_le]; constructor <;> nlinarith [sq_nonneg u.1,sq_nonneg u.2.2]
  have d : |u.2.2| ≤ 2^0 := by rw [pow_zero,abs_le]; constructor <;> nlinarith [sq_nonneg u.1,sq_nonneg u.2.1]
  obtain ⟨x,hx,ex⟩ := dyadic b 0 a
  obtain ⟨y,hy,ey⟩ := dyadic b 0 c
  obtain ⟨z,hz,ez⟩ := dyadic b 0 d
  simp only [zero_add] at hx hy hz
  refine ⟨(x,y,z),⟨hx,hy,hz⟩,?_⟩
  simp only [err,len,inner,lift,Prod.fst_sub,Prod.snd_sub]
  linarith only [ex,ey,ez]

theorem free_plane {u : R} (hu : len u = 1) {a : ℝ} {B : ℕ}
    (ha : |a| ≤ 2^B) (b : ℕ) :
    ∃ (w : V) (c : ℚ), dot w w = 1 ∧ err (lift w) u ≤ step b^2 ∧
      ((c:ℝ)-a)^2 ≤ step b^2 ∧ Bound (24*b+112) w ∧ Height (B+b) c := by
  obtain ⟨x,hx,ex⟩ := approximate hu (b+4)
  obtain ⟨c,hc,ec⟩ := dyadic b B ha
  have g := guard_bits b
  have h := free_error hu ex (by linarith only [g.1,sq_nonneg (step (b+4))])
  exact ⟨free x,c,h.1,by linarith only [h.2,g.2,sq_nonneg (step (b+4))],
    ec,hx.free.mono (by omega),hc⟩

theorem seam_plane {u v₀ : R} (hu : len u = 1) (hv : inner v₀ u = 0)
    {n p q : V} (hn : dot n n = 1) (ne : q ≠ p) (inc : dot p n = dot q n)
    {B : ℕ} (bn : Bound B n) (bp : Bound B p) (bq : Bound B q)
    (b : ℕ) (rel : err (lift (q-p)) v₀ ≤ step (b+4)^2 * len (lift (q-p))) :
    ∃ (w : V) (c : ℚ), dot w w = 1 ∧ dot p w = c ∧ dot q w = c ∧
      err (lift w) u ≤ step b^2 ∧ Bound (672*(B+b+4)+472) w ∧
      Height (2019*(B+b+4)+1418) c := by
  obtain ⟨x,hx,ex⟩ := approximate hu (b+4)
  have g := guard_bits b
  have t := transmitted_error hn (sub_ne_zero.mpr ne) (by rw [dot_sub,inc,sub_self])
    hu hv rel ex (by linarith only [g.1])
  have cost := pencil_height (b:=B+b+4) (bn.mono (by omega)) (bp.mono (by omega))
    (bq.mono (by omega)) (hx.mono (by omega))
  have hit := seam hn ne inc x
  refine ⟨_,_,hit.1,hit.2.1,hit.2.2,?_,cost⟩
  change err (lift (transmit n (q-p) x)) u ≤ _
  linarith only [g.2,t.2.2]

#print axioms free_plane
#print axioms seam_plane
end SaddleMount.EffectivePlane
