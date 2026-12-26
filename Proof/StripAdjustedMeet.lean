import StripAdjusted

noncomputable section
namespace PairedInteger.Strip.Socket
open SaddleMount ExplicitNormal EffectivePlane TrianglePair.Approx TrianglePair.Approx.Quant
open SaddleMount.Strip (value)
open SaddleMount.Strip.Source (normalBits rootPlane tangentPlane offset_accurate)
set_option maxHeartbeats 250000

variable {m k j : ℕ} {a b n y z : Plane} {p x : Vec}

open SaddleMount.Strip.Source (SmallCorrection)
open SaddleMount.Strip.Terminal (direction fraction)

theorem common_error {c : Plane} {v : R} {e : ℝ} (h : det a b c ≠ 0)
    (ha : dot a.1 a.1 = 1) (hb : dot b.1 b.1 = 1) (hc : dot c.1 c.1 ≤ 4)
    (ea : (residual a v)^2 ≤ e) (eb : (residual b v)^2 ≤ e) (ec : (residual c v)^2 ≤ e) :
    (det a b c : ℝ)^2 * err v (lift (meet a b c)) ≤ 27*e := by
  have x (u w : Vec) (q : dot u u = 1 ∧ dot w w ≤ 4 ∨ dot w w = 1 ∧ dot u u ≤ 4) :
      len (lift (cross u w)) ≤ 4 := by
    rw [lift_crossR]
    apply (cross_bound _ _).trans
    rcases q with ⟨e,k⟩|⟨e,k⟩
    · rw [unit_lift e,one_mul,lift_len]; exact_mod_cast k
    · rw [unit_lift e,mul_one,lift_len]; exact_mod_cast k
  rw [err,← len_smul,residual_formula h]
  apply (len_sum _ _ _).trans
  rw [len_smul,len_smul,len_smul]
  have ta := mul_le_mul_of_nonneg_left (x _ _ (.inl ⟨hb,hc⟩)) (sq_nonneg (residual a v))
  have tb := mul_le_mul_of_nonneg_left (x _ _ (.inr ⟨ha,hc⟩)) (sq_nonneg (residual b v))
  have tc := mul_le_of_le_one_right (sq_nonneg (residual c v)) (len_cross ha hb)
  linarith only [ta,tb,tc,ea,eb,ec]

theorem adjusted_close {A B N : Plane} {s t : ℚ} (v : Target a b n p x)
    (h : budget a b n p x ≤ m) (g : j+4*m+5 ≤ k)
    (ha : Near (normalBits k) a A) (hb : Near (normalBits k) b B)
    (hn : Adjusted k n N)
    (hs : |(s:ℝ)| ≤ step k) (ht : |(t:ℝ)| ≤ step k) :
    det A B N ≠ 0 ∧
    err (lift (meet (offset A s) (offset B s) (offset N t))) (lift p) ≤ step j^2 := by
  obtain ⟨_,u,w⟩ := v.raw
  obtain ⟨d,_,hp,_⟩ := v.estimates h
  have f : j+4*m+3 ≤ normalBits k - 1 := by unfold normalBits; omega
  have r : j+4*m+3 ≤ normalBits k := by omega
  have q := determinant (a:=A) (b:=B) (c:=N) (k:=j) ha.unit hb.unit
    (normalized u) (normalized w) d (ha.mono r).axis (hb.mono r).axis
    (hn.axis.trans (step2_down f))
  have pos := half_pos (step_pos (4*m))
  have ne : det A B N ≠ 0 := by exact_mod_cast abs_pos.mp (pos.trans_le q)
  refine ⟨ne,?_⟩
  have bnd : (k-1)+1 ≤ k := by omega
  have l : m ≤ k := by omega
  have z : step (k-1) = 2*step k := by
    have y := step_split (k-1) 1
    rw [Nat.sub_add_cancel (show 1 ≤ k by omega),show step 1 = 1/2 by norm_num [step]] at y
    linarith only [y]
  have e := shifted hp v.foot ha l hs bnd
  have b' := shifted hp v.child hb l hs bnd
  rw [z] at e b'
  have o := common_error (a:=offset A s) (b:=offset B s) (c:=offset N t)
    ne ha.unit hb.unit hn.hi e b' (hn.deviation hp v.lateral l ht)
  have lo := pow_le_pow_left₀ pos.le q 2
  rw [sq_abs] at lo
  rw [Quant.flip]
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos pos)
  exact (mul_le_mul_of_nonneg_right lo (error_nonneg _ _)).trans
    (o.trans (by
      have a := step2_down g
      rw [step_split (j+4*m) 5,step_split,show step 5 = 1/32 by norm_num [step]] at a
      linarith only [a,sq_nonneg (step j*step (4*m))]))

#print axioms adjusted_close
end PairedInteger.Strip.Socket
end
