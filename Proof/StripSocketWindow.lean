import StripSocketRow

noncomputable section
namespace PairedInteger.Strip.Socket
open SaddleMount ExplicitNormal EffectivePlane TrianglePair.Approx TrianglePair.Approx.Quant
open SaddleMount.Strip (value)
set_option maxHeartbeats 280000

variable {m k j : ℕ} {a b c A B C : Plane} {p : Vec} {r s t : ℝ}

theorem RowFit.close (u : RowFit m k a A r) (v : RowFit m k b B s)
    (w : RowFit m k c C t) (z : safe m (det a b c)) (l : j+7*m+4 ≤ k)
    (hp : within m p) (ha : value p a = 0) (hb : value p b = 0) (hc : value p c = 0) :
    det A B C ≠ 0 ∧ err (lift (meet A B C)) (lift p) ≤ step j^2 := by
  have h := u.determinant v w z (by omega)
  have pos := half_pos (step_pos (4*m))
  have ne : det A B C ≠ 0 := by exact_mod_cast abs_pos.mp (pos.trans_le h)
  refine ⟨ne,?_⟩
  rw [Quant.flip]
  have lo := pow_le_pow_left₀ pos.le h 2
  rw [sq_abs] at lo
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos pos)
  apply (mul_le_mul_of_nonneg_right lo (error_nonneg _ _)).trans
  rw [err,← len_smul,residual_formula ne]
  apply (len_sum _ _ _).trans
  simp only [len_smul]
  have cros {a b : Vec} (ha : within m a) (hb : within m b) :
      len (lift (cross a b)) ≤ ((2:ℝ)^(2*m))^2 := by
    rw [lift_crossR,two_mul,pow_add,mul_pow]
    exact (cross_bound _ _).trans (mul_le_mul ha hb (nonneg _) (sq_nonneg _))
  have term {d : Plane} {x y : Vec} (hx : within m x) (hy : within m y)
      (g : residual d (lift p)^2 ≤ (step k*2^(m+1))^2) :
      residual d (lift p)^2 * len (lift (cross x y)) ≤ (step j * step (4*m) * (1/8))^2 := by
    apply (mul_le_mul g (cros hx hy) (nonneg _) (sq_nonneg _)).trans
    rw [←mul_pow,mul_assoc (step k),←pow_add]
    have t := spend (j:=j+4*m+3) (m:=m+1+2*m) (k:=k) (by omega)
    rw [step_split (j+4*m) 3,step_split,show step 3 = 1/8 by norm_num [step]] at t
    exact pow_le_pow_left₀ (mul_nonneg (step_pos _).le (by positivity)) t 2
  linarith only [term v.actual w.actual (u.on hp ha),term w.actual u.actual (v.on hp hb),
    term u.actual v.actual (w.on hp hc),sq_nonneg (step j * step (4*m))]

theorem RowFit.inside {q : Vec} (v : RowFit m k a A r) (h : within m p)
    (w : value p a < 0) (z : safe m (value p a)) (g : 3*m+3 ≤ k)
    (u : err (lift q) (lift p) ≤ step (3*m+3)^2) :
    residual A (lift q) < 0 := by
  have e := v.deviation h
  have aa := (cauchy_sq (lift q-lift p) (lift A.1)).trans
    (mul_le_mul u v.actual (nonneg _) (sq_nonneg _))
  rw [←mul_pow] at aa
  have t := (sq_le_sq.mp aa).trans_eq (abs_of_pos (mul_pos (step_pos _) (by positivity)))
  have d : inner (lift q-lift p) (lift A.1) = residual A (lift q) - residual A (lift p) := by
    simp [EffectivePlane.residual,inner];ring
  rw [d] at t
  have v' : step (2*m) ≤ r * |(value p a:ℝ)| := by
    rw [two_mul,step_split]
    exact mul_le_mul v.floor z (step_pos _).le ((step_pos _).le.trans v.floor)
  rw [abs_of_neg (show (value p a:ℝ) < 0 by exact_mod_cast w),mul_neg] at v'
  have n := spend (j:=2*m+3) (m:=m) (k:=k) (by omega)
  have p' := spend (j:=2*m+3) (m:=m) (k:=3*m+3) (by omega)
  have b := step_down (show 2*m+3 ≤ k by omega)
  rw [step_split (2*m) 3,show step 3 = 1/8 by norm_num [step]] at n p' b
  linarith only [n,p',b,(abs_le.mp e).2,(abs_le.mp t).2,v',step_pos (2*m)]

#print axioms RowFit.close
#print axioms RowFit.inside
end PairedInteger.Strip.Socket
end
