import StripAdjustedPlane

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

theorem directionNorm (x : Vec) (hb : dot b.1 b.1 = 1) :
    len (lift (direction b x)) ≤ len (lift x) := by
  rw [lift_len,lift_len,SaddleMount.Strip.Terminal.direction,dot_comm x]
  rw [SaddleMount.Strip.Terminal.perpendicular_component hb]
  exact Rat.cast_le.mpr (sub_le_self _ (sq_nonneg _))

theorem adjusted_ratio {A B : Plane} (v : Target a b n p x) (h : budget a b n p x ≤ m)
    (g : 2*m+1 ≤ k) (f : Near (normalBits k) b B) (w : Near (normalBits k) a A)
    (hc : Adjusted k n z) :
    dot (direction B x) A.1 ≠ 0 ∧ |fraction A B z x| ≤ 2^(3*m+2) := by
  have t := v.denominator h g f w
  have e : 0 < |(dot (direction B x) A.1:ℝ)| := (step_pos _).trans_le t
  have r := cauchy_sq (lift (direction B x)) (lift z.1)
  have l : len (lift z.1) ≤ 4 := by rw [lift_len];exact_mod_cast hc.hi
  have u := r.trans (mul_le_mul ((directionNorm (b:=B) _ f.unit).trans (v.estimates h).2.2.2)
    l (nonneg _) (sq_nonneg _))
  rw [lift_dot,show ((2:ℝ)^m)^2*4 = (2^(m+1))^2 by rw [pow_succ]; ring] at u
  have q := (sq_le_sq.mp u).trans_eq (abs_of_pos (by positivity))
  refine ⟨by exact_mod_cast abs_pos.mp e,?_⟩
  have y : |(fraction A B z x:ℝ)| ≤ 2^(3*m+2) := by
    rw [fraction,Rat.cast_div,abs_div,div_le_iff₀ e]
    apply q.trans
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left t (by positivity : (0:ℝ) ≤ 2^(3*m+2)))
    rw [show 3*m+2=(m+1)+(2*m+1) by omega,pow_add _ (m+1) (2*m+1),step]
    field_simp
  exact_mod_cast y

theorem adjusted_margin (v : Adjusted k n z) {r : ℚ} (g : 4*m+5 ≤ k) (u : |r| ≤ 2^(3*m+2)) :
    0 < axial (parameter k) z + lateral (parameter k) z * r := by
  obtain ⟨f,_,t,y,_⟩ := adjusted_bounds v
  have p : 0 < parameter k := by unfold parameter;positivity
  have i : 8/(parameter k) * 2^(3*m+2) ≤ 1/4 := by
    rw [div_mul_eq_mul_div,div_le_div_iff₀ p (by norm_num),one_mul,
      show (8:ℚ)=2^3 by norm_num,show (4:ℚ)=2^2 by norm_num,←pow_add,←pow_add,parameter]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have h := (mul_le_mul y u (abs_nonneg _) (by positivity)).trans i
  rw [←abs_of_pos t,←abs_mul] at h
  linarith only [f,(abs_le.mp h).1]

def result (a b z : Plane) (x : Vec) (k : ℕ) :=
  attach a b (makeSide (parameter k) a z) x (lateral (parameter k) z) k

def Focus (a b z d : Plane) (x : Vec) (k : ℕ) : Prop :=
  let u := axial (parameter k) z
  let t := lateral (parameter k) z
  ∃ y r : ℚ, 0 < y ∧ 0 < u+t*r ∧ r ≤ fraction a b z x ∧ fraction a b z x-r ≤ 1/2^k ∧
    d = y • (u • b + t • (z - r • (a-b)))

def Attached (A B Z : Plane) (p x : Vec) (k j : ℕ) : Prop :=
    let C := makeSide (parameter k) A Z
    let D := result A B Z x k
    Weld A B C D ∧ Focus A B Z D x k ∧
    err (lift (meet A B C)) (lift p) ≤ step j^2 ∧
    err (lift (rear A B C (-(width k)^2))) (lift p) ≤ step j^2

theorem adjusted_attachment {A B : Plane}
    (v : Target a b n p x) (h : budget a b n p x ≤ m) (g : j+4*m+5 ≤ k)
    (ha : Near (normalBits k) a A) (hb : Near (normalBits k) b B)
    (hn : Adjusted k n z) (q : dot z.1 A.1 = 0) :
    Attached A B z p x k j := by
  let P := parameter k
  let C := makeSide P A z
  have i : |((0:ℚ):ℝ)| ≤ step k := by simp [(step_pos k).le]
  obtain ⟨e,l⟩ := adjusted_close v h g ha hb hn i i
  have f := adjusted_close v h g ha hb hn
    ((width_small k).2.2.trans (step_down (Nat.le_succ k))) (back_bound (by omega) hn)
  obtain ⟨r,s⟩ := adjusted_ratio v h (by omega : 2*m+1 ≤ k) hb ha hn
  have pos := adjusted_margin hn (by omega : 4*m+5 ≤ k) s
  have t := (adjusted_bounds hn).2.2.1
  have d : det A B C ≠ 0 := (shifted_meet hn e 0).1
  have u : dot C.1 C.1 = 1 := make_unit ha.unit q P
  have z' : 0 < fraction A B C x := by
    unfold C makeSide
    rw [slope_read r]
    exact pos
  obtain ⟨o,g₁,g₂,g₃,y,w,a⟩ := connection (a:=A) (b:=B) (n:=z)
    (u:=axial P z) u d t rfl r pos k
  refine ⟨⟨ha.unit,hb.unit,u,o,d,g₁,g₂,g₃,y,w,fun x => localInterior u d z' _ x⟩,a,?_,?_⟩
  · have m := (shifted_meet hn e 0).2
    simp only [EffectivePlane.rear,offsetSide,mul_zero,EffectivePlane.offset,add_zero,Prod.mk.eta] at m l
    rw [m]
    exact l
  · rw [(shifted_meet hn e _).2]
    exact f.2

#print axioms adjusted_attachment
end PairedInteger.Strip.Socket
end
