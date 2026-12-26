import StripSocketLine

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


theorem linear_meet {u v x y : ℚ} (h : det A B C ≠ 0) (hv : 0 < v) (hy : 0 < y) :
    det A (u • A + v • B) (x • A + y • C) ≠ 0 ∧
      meet A (u • A + v • B) (x • A + y • C) = meet A B C := by
  have e : det A (u • A + v • B) (x • A + y • C) =
      v*y*det A B C := by simp [det,dot,cross];ring
  have z := e.trans_ne (mul_ne_zero (mul_pos hv hy).ne' h)
  obtain ⟨a,b,c⟩ := EffectivePlane.incidence h
  refine ⟨z,meet_eq z a ?_ ?_⟩
  · apply sub_eq_zero.mp
    rw [←value,value_add,value_smul,value_smul,value,value,a,b];ring
  · apply sub_eq_zero.mp
    rw [←value,value_add,value_smul,value_smul,value,value,a,c];ring

theorem residual_value (a : Plane) (p : Vec) :
    residual a (lift p) = (value p a:ℝ) := by
  rw [EffectivePlane.residual,lift_dot,value,Rat.cast_sub]

theorem line_negative {p : Vec} (h : dot p A.1 = A.2)
    (v : residual B (lift p) < 0) (L : List Hinge) (x : ℚ) {y : ℚ} (hy : 0 < y) :
    residual (carryPlanes L (x • A + y • B)) (lift (applyPath L p)) < 0 := by
  have e : value (applyPath L p) (carryPlanes L (x • A + y • B)) = value p (x • A + y • B) := by
    rw [value,dot_comm,carry_eval,dot_comm];rfl
  rw [residual_value,e,value_add,value_smul,value_smul,value,h,sub_self,mul_zero,zero_add]
  rw [residual_value] at v
  exact_mod_cast mul_neg_of_pos_of_neg hy (show value p B < 0 by exact_mod_cast v)

def CornerFit (m j : ℕ) (L : List Hinge) (A B C : Plane) (p : Vec) : Prop :=
  let D := carryPlanes L A
  det D B C ≠ 0 ∧
  err (lift (meet D B C)) (lift (applyPath L p)) ≤ step j^2 ∧
  ∀ n E, LineFit m (j+7*m+4) L A n E → value p n < 0 → safe m (value p n) →
    residual E (lift (meet D B C)) < 0

theorem corner_fit (h : RowFit m (j+7*m+4) a A r) (u : LineFit m (j+7*m+4) L A b B)
    (v : LineFit m (j+7*m+4) L A c C) (z : safe m (det a b c)) (hp : within m p)
    (ha : value p a = 0) (hb : value p b = 0) (hc : value p c = 0) (f : 3*m+3 ≤ j) :
    CornerFit m j L A B C p := by
  obtain ⟨x,q,r₁,s₁,b',s₁',rfl⟩ := u
  obtain ⟨y,w,r₂,s₂,c',s₂',rfl⟩ := v
  obtain ⟨g,d⟩ := h.close b' c' z le_rfl hp ha hb hc
  obtain ⟨e,l⟩ := linear_meet (u:=r₁) (x:=r₂) g s₁' s₂'
  refine ⟨carry_det L e,?_,fun n E t hn hsafe => ?_⟩
  · rw [carry_meet L e,l,moved_err];exact d
  obtain ⟨T,_,r₃,s₃,g',s₃',rfl⟩ := t
  have neg := g'.inside hp hn hsafe (by omega) (d.trans (step2_down f))
  rw [carry_meet L e,l]
  exact line_negative (EffectivePlane.incidence g).1 neg L r₃ s₃'

#print axioms corner_fit
end PairedInteger.Strip.Socket
end
