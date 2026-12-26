import StripSocketUnturn

noncomputable section
namespace PairedInteger.Strip.Socket
open SaddleMount ExplicitNormal EffectivePlane TrianglePair.Approx TrianglePair.Approx.Quant
open SaddleMount.Strip (value)
set_option maxHeartbeats 280000

variable {m k j : ℕ} {a b c A B C : Plane} {p : Vec} {r s t : ℝ}

open SaddleMount.Strip.Source (normalBits carryPlanes carry_meet carry_eval carry_det
  makeSide lateral axial)
open SaddleMount.Develop (Hinge applyPath)
open SaddleMount.Strip (parameter fresh value_add value_smul)
variable {n N : Plane} {L : List Hinge}

theorem Near.row (v : Near k a A) (w : within m a.1) (z : a.1 ≠ 0) :
    RowFit m k a A (weight a) := by
  have o : (1:ℝ) ≤ (2^m)^2 := one_le_pow₀ (one_le_pow₀ (by norm_num))
  exact ⟨weight_lower z w,(normalized z).trans_le o,(unit_lift v.unit).trans_le o,v.axis,v.offset⟩

theorem Near.opposite (v : Near k (-a) A) : Near k a (-A) := by
  have f : weight (-a) = weight a := by simp [weight,len,inner,lift]
  refine ⟨by simp [dot] at *;exact v.unit,?_,?_⟩
  · have t := v.axis
    have e : err (lift (-A).1) (normal a) = err (lift A.1) (normal (-a)) := by
      simp [normal,f,err,len,inner,lift]
      ring
    exact e.trans_le t
  · rw [Prod.snd_neg,Rat.cast_neg]
    have u := v.offset
    rw [f,Prod.snd_neg,Rat.cast_neg,mul_neg,sub_neg_eq_add] at u
    rw [←neg_add',abs_neg]
    exact u

theorem Adjusted.row (v : Adjusted k n N) (w : within m n.1) (z : n.1 ≠ 0) (h : 1 ≤ m) :
    RowFit m (normalBits k-1) n N (weight n) := by
  have o : (4:ℝ) ≤ (2^m)^2 := by
    rw [←pow_mul,show (4:ℝ)=2^2 by norm_num]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  refine ⟨weight_lower z w,(normalized z).trans_le (by linarith only [o]),?_,v.axis,v.offset⟩
  rw [within,lift_len]
  exact (show (dot N.1 N.1:ℝ) ≤ 4 by exact_mod_cast v.hi).trans o

def LineFit (m k : ℕ) (L : List Hinge) (A n C : Plane) : Prop :=
  ∃ N : Plane, ∃ q : ℝ, ∃ u t : ℚ, RowFit m k n N q ∧ 0 < t ∧
    C = carryPlanes L (u • A + t • N)

theorem RowFit.wall (v : RowFit m k n N r) (A : Plane) (L : List Hinge) :
    LineFit m k L A n (carryPlanes L N) :=
  ⟨N,r,0,1,v,one_pos,by simp⟩

theorem RowFit.fresh_wall (v : RowFit m k n N r) (A : Plane) (L : List Hinge)
    {P : ℚ} (h : 0 < P) :
    LineFit m k L A n (carryPlanes L (fresh P A N)) :=
  ⟨N,r,_,_,v,show 0 < 2*P/(P^2+1) by positivity,rfl⟩

theorem RowFit.make_wall (v : RowFit m k n N r) (A : Plane) (L : List Hinge) (j : ℕ) :
    LineFit m k L A n (carryPlanes L (makeSide (parameter j) A N)) :=
  ⟨N,r,_,_,v,show 0 < lateral (parameter j) N from div_pos
    (by unfold parameter; positivity) (SaddleMount.Strip.Source.factor_pos _ _),rfl⟩

theorem LineFit.loosen {i l : ℕ} (v : LineFit m k L A n C) (h : m ≤ i) (g : l ≤ k) :
    LineFit i l L A n C := by
  obtain ⟨f,e,q,t,z,p,u⟩ := v
  exact ⟨f,e,q,t,z.loosen h g,p,u⟩

theorem focus_line {x : Vec} (v : Target a b n p x) (h : budget a b n p x ≤ m)
    (g : j+6*m+6 ≤ k) (f : Near (normalBits k) b B) (u : Near (normalBits k) a A)
    (w : Adjusted k n N) (e : Focus A B N C x k) (L : List Hinge) :
    LineFit (3*m+6) j L B (tangent0 a n x) (carryPlanes L C) := by
  obtain ⟨y,r,p',_,q,z,o⟩ := e
  have r' := terminal_fit v h g f u w q z
  let a := axial (parameter k) N
  let t := lateral (parameter k) N
  have ht : 0 < t := (adjusted_bounds w).2.2.1
  refine ⟨_,_,y*(a+t*r),y*t,r',mul_pos p' ht,congrArg _ (o.trans ?_)⟩
  change y • (a • B + t • (N - r • (A-B))) = _
  module

#print axioms focus_line
end PairedInteger.Strip.Socket
end
