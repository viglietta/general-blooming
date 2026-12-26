import StripAdjustedMeet

noncomputable section
namespace PairedInteger.Strip.Socket
open SaddleMount ExplicitNormal EffectivePlane TrianglePair.Approx TrianglePair.Approx.Quant
open SaddleMount.Strip (value)
open SaddleMount.Strip.Source (normalBits rootPlane tangentPlane offset_accurate)
set_option maxHeartbeats 250000

variable {m k j : ℕ} {a b n y z : Plane} {p x : Vec}

open SaddleMount.Strip.Source (SmallCorrection)
open SaddleMount.Strip.Terminal (direction fraction)

open SaddleMount.Strip.Source (normFactor axial lateral makeSide)
open SaddleMount.Strip (parameter parameter_large Weld)
open SaddleMount.Strip.Terminal (attach connection localInterior slope_read)
open SaddleMount.Strip.Terminal (direction fraction)

theorem make_unit (ha : dot a.1 a.1 = 1) (hn : dot n.1 a.1 = 0) (P : ℚ) :
    dot (makeSide P a n).1 (makeSide P a n).1 = 1 := by
  have u := SaddleMount.Strip.Source.factor_pos P n
  rw [makeSide,Prod.fst_add,Prod.smul_fst,Prod.smul_fst,SaddleMount.Strip.spread,
    dot_scale,dot_comm n.1,dot_scale,dot_scale,dot_comm a.1,dot_scale,hn,dot_scale,
    dot_comm a.1,dot_scale,ha]
  unfold lateral axial
  field_simp
  unfold normFactor
  ring

theorem adjusted_bounds (v : Adjusted k n z) :
    let P := parameter k
    1/2 ≤ axial P z ∧ axial P z ≤ 1 ∧ 0 < lateral P z ∧ lateral P z ≤ 8/P ∧
    axial P z / lateral P z ≤ 2*P := by
  intro P
  have e : 8 ≤ P := parameter_large k
  have f : 0 < P := by linarith only [e]
  have h := SaddleMount.Strip.Source.factor_pos P z
  have a : P^2 / 4 ≤ normFactor P z := by
    unfold normFactor
    linarith only [mul_le_mul_of_nonneg_left v.lo (sq_nonneg P)]
  have b : normFactor P z ≤ 4*P^2 := by
    unfold normFactor
    linarith only [mul_le_mul_of_nonneg_left v.hi (sq_nonneg P)]
  have j : 0 < lateral P z := div_pos (by positivity) h
  refine ⟨?_,?_,j,?_,?_⟩
  · rw [axial,le_div_iff₀ h]
    nlinarith only [e,a]
  · rw [axial,div_le_iff₀ h];linarith
  · rw [lateral,div_le_div_iff₀ h f];linarith only [a]
  · rw [div_le_iff₀ j,axial,lateral,←mul_div_assoc,div_le_div_iff_of_pos_right h]
    linarith only [b]

def offsetSide (z : Plane) (k : ℕ) (s : ℚ) :=
  -(axial (parameter k) z / lateral (parameter k) z) * s

theorem back_bound (h : 1 ≤ k) (v : Adjusted k n z) :
    |(offsetSide z k (-(width k)^2):ℝ)| ≤ step k := by
  let P := parameter k
  obtain ⟨u,_,f,_,q⟩ := adjusted_bounds v
  have l : 2 ≤ P := by unfold P;linarith only [parameter_large k]
  have t : 0 < P := by linarith only [l]
  have w : 0 < width k := SaddleMount.Strip.span_pos l
  have e : (offsetSide z k (-(width k)^2)) ≤ 1/2^k := by
    rw [offsetSide,neg_mul_neg]
    apply (mul_le_mul q (pow_le_pow_left₀ w.le (SaddleMount.Strip.span_bounds l).2 2)
      (sq_nonneg _) (show 0 ≤ 2*P by positivity)).trans
    rw [show 2*parameter k*(4/P)^2 = 32/P by change 2*P*(4/P)^2=_;field_simp;ring]
    rw [div_le_div_iff₀ t (by positivity),one_mul,show (32:ℚ)=2^5 by norm_num,←pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have p : 0 ≤ offsetSide z k (-(width k)^2) := by
    rw [offsetSide,neg_mul_neg]
    exact mul_nonneg (div_nonneg (by linarith only [u]) f.le) (sq_nonneg _)
  rw [←Rat.cast_abs,abs_of_nonneg p]
  have g := (Rat.cast_le (K:=ℝ)).mpr e
  push_cast at g
  exact g

theorem shifted_meet (v : Adjusted k n z) (d : det a b z ≠ 0) (s : ℚ) :
    let c := makeSide (parameter k) a z
    det a b c ≠ 0 ∧ rear a b c s =
      meet (offset a s) (offset b s) (offset z (offsetSide z k s)) := by
  intro c
  let u := axial (parameter k) z
  let t := lateral (parameter k) z
  have ht : 0 < t := (adjusted_bounds v).2.2.1
  have e : det a b c = t*det a b z := by
    change det a b (u • a + t • z) = _
    simp [det,cross,dot];ring
  have ne := e.trans_ne (mul_ne_zero ht.ne' d)
  refine ⟨ne,?_⟩
  have hd : det (offset a s) (offset b s) (offset z (offsetSide z k s)) ≠ 0 := d
  obtain ⟨f,g,h⟩ := SaddleMount.EffectivePlane.incidence hd
  apply meet_eq (show det (offset a s) (offset b s) c ≠ 0 from ne) f g
  let X := meet (offset a s) (offset b s) (offset z (offsetSide z k s))
  change dot X a.1 = a.2+s at f
  change dot X z.1 = z.2+ -(u/t)*s at h
  change dot X (u • a.1 + t • z.1) = u*a.2+t*z.2
  rw [dot_comm,dot_add,dot_scale,dot_scale,dot_comm a.1,dot_comm z.1,f,h]
  field_simp;ring

#print axioms shifted_meet
#print axioms back_bound
end PairedInteger.Strip.Socket
end
