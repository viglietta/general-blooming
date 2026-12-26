import StripSocketWeld

noncomputable section
namespace PairedInteger.Strip.Socket
open SaddleMount ExplicitNormal EffectivePlane TrianglePair.Approx TrianglePair.Approx.Quant
open SaddleMount.Strip (value)
open SaddleMount.Strip.Source (normalBits rootPlane tangentPlane offset_accurate)
set_option maxHeartbeats 250000

variable {m k j : ℕ} {a b n y z : Plane} {p x : Vec}

open SaddleMount.Strip (parameter parameter_large fresh span span_pos span_bounds)

theorem rear_formula (h : det a b n ≠ 0) (k : ℕ) :
    let S := span (parameter k)
    rear a b (fresh (parameter k) a n) (-(S^2)) =
      meet (offset a (-(S^2))) (offset b (-(S^2))) (offset n S) := by
  intro S
  have p : 2 ≤ parameter k := by linarith only [parameter_large k]
  have r : alpha k * S = beta k := by
    have z : 0 < parameter k ^ 2 - 1 := by nlinarith
    unfold alpha S beta span
    field_simp
  have hd : det (offset a (-(S^2))) (offset b (-(S^2))) (offset n S) ≠ 0 := h
  obtain ⟨u,v,w⟩ := SaddleMount.EffectivePlane.incidence hd
  apply meet_eq (show det (offset a (-(S^2))) (offset b (-(S^2))) (fresh (parameter k) a n) ≠ 0 from
    (fresh_det h k).1) u v
  let X := meet (offset a (-(S^2))) (offset b (-(S^2))) (offset n S)
  change dot X a.1 = a.2 + -(S^2) at u
  change dot X n.1 = n.2 + S at w
  change dot X (alpha k • a.1 + beta k • n.1) = alpha k*a.2 + beta k*n.2
  rw [dot_comm,dot_add,dot_scale,dot_scale,dot_comm a.1,dot_comm n.1,u,w,←r]
  ring

def width (k : ℕ) := span (parameter k)

theorem width_small (k : ℕ) :
    0 < (width k:ℝ) ∧ (width k:ℝ) ≤ step (k+1) ∧ |((-(width k)^2:ℚ):ℝ)| ≤ step (k+1) := by
  have p : 2 ≤ parameter k := by linarith only [parameter_large k]
  have t : 0 < (width k:ℝ) := by exact_mod_cast span_pos p
  have h : (width k:ℝ) ≤ step (k+1) := by
    apply (Rat.cast_le.mpr (span_bounds p).2).trans
    rw [step,parameter,Rat.cast_div,Rat.cast_pow,Rat.cast_ofNat,Rat.cast_ofNat,
      div_le_div_iff₀ (by positivity) (by positivity),one_mul,show (4:ℝ)=2^2 by norm_num,←pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  refine ⟨t,h,?_⟩
  rw [Rat.cast_neg,Rat.cast_pow,abs_neg,abs_of_nonneg (sq_nonneg _),pow_two]
  exact (mul_le_of_le_one_right t.le (h.trans (step_small _))).trans h

theorem shifted (hp : within m p) (p₀ : value p a = 0)
    (h : Near (normalBits k) a y) (w : m ≤ k) {s : ℚ} (hs : |(s:ℝ)| ≤ step k)
    (g : j+1 ≤ k) : residual (offset y s) (lift p)^2 ≤ step j^2 := by
  have v := (sq_le_sq.mp (deviation hp p₀ h w)).trans_eq (abs_of_pos (step_pos k))
  have d : residual (offset y s) (lift p) = residual y (lift p) - (s:ℝ) := by
    simp [offset,EffectivePlane.residual];ring
  have b := (abs_sub _ _).trans (add_le_add v hs)
  have t := step_down g
  rw [step_split,show step 1 = 1/2 by norm_num [step]] at t
  rw [d]
  exact sq_le_sq.mpr ((b.trans (show _ ≤ step j by linarith only [t])).trans (le_abs_self _))

theorem Target.back (v : Target a b n p x) (h : budget a b n p x ≤ m) (g : j+4*m+4 ≤ k) :
    let A := rootPlane a k
    let B := rootPlane b k
    let C := entering a n k
    err (lift (rear A B C (-(width k)^2))) (lift p) ≤ step j^2 := by
  intro A B C
  let N := tangentPlane A n k
  obtain ⟨f,u,t,_,y,_⟩ := v.solve h (show j+4*m+3 ≤ k by omega)
  have s : j+4*m+3 ≤ normalBits k := by unfold normalBits;omega
  obtain ⟨_,hb,hn⟩ := v.raw
  obtain ⟨d,_,hp,_⟩ := v.estimates h
  have w : m ≤ k := by omega
  have i : j+4*m+3+1 ≤ k := g
  have z := width_small k
  have sq := z.2.2.trans (step_down (Nat.le_succ k))
  have l : |(width k:ℝ)| ≤ step k :=
    (abs_of_pos z.1).trans_le (z.2.1.trans (step_down (Nat.le_succ k)))
  let r := -(width k)^2
  have eq : rear A B C r = meet (offset A r) (offset B r) (offset N (width k)) := rear_formula y k
  rw [eq]
  exact (meet_close (a:=offset A r) (b:=offset B r) (c:=offset N (width k))
    (X:=lift p) f.unit u.unit t.unit (normalized hb) (normalized hn) d
    (f.mono s).axis (u.mono s).axis (t.mono s).axis
    (shifted hp v.foot f w sq i) (shifted hp v.child u w sq i)
    (shifted hp v.lateral t w l i)).2

#print axioms Target.back
end PairedInteger.Strip.Socket
end
