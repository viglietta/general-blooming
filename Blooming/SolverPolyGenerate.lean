import SolverPolyFrame

namespace FiniteDrawing.FiniteZero.Thom
open Polynomial
noncomputable section

variable {P Q p q v r w S V : Poly} {t : ℕ}

theorem Represents.cross (a : Represents P Q S V) (b : Represents P Q r w) :
    ∃ c, S*w - V*r = c*P := by
  obtain ⟨u,rfl⟩ := a
  obtain ⟨z,rfl⟩ := b
  exact ⟨u*w-V*z,by ring⟩

theorem cancel_right_poly (h : P ≠ 0) (e : p*P = q*P) : p = q := by
  by_contra ne
  exact product_ne (sub_ne_zero.mpr ne) h (by rw [sub_mul,e,sub_self])

theorem Frame.generate (h : Frame P Q p v r w) (nz : P ≠ 0) (b : Represents P Q S V) :
    ∃ a c, S = a*p + c*r ∧ V = a*v + c*w ∧ S*w - V*r = a*P := by
  obtain ⟨a,ha⟩ := b.cross h.curr
  obtain ⟨c,hc⟩ := h.prev.cross b
  refine ⟨a,c,cancel_right_poly nz ?_,cancel_right_poly nz ?_,ha⟩
  · calc
      S*P = (S*w - V*r)*p + (p*V - v*S)*r := by rw [← h.det]; ring
      _ = _ := by rw [ha,hc]; ring
  · calc
      V*P = (S*w - V*r)*v + (p*V - v*S)*w := by rw [← h.det]; ring
      _ = _ := by rw [ha,hc]; ring

theorem Frame.multiple (h : Frame P Q p v r w) (nz : P ≠ 0)
    (lt : t < natDegree p) (le : r = 0 ∨ natDegree r ≤ t)
    (b : Admissible P Q t S V) : ∃ c, S = c*r ∧ V = c*w := by
  obtain ⟨a,c,hs,hv,ha⟩ := h.generate nz b.1
  have zero : a = 0 := by
    by_contra na
    have e : (a*P).coeff (natDegree (a*P)) ≠ 0 := lc_ne (product_ne na nz)
    apply e
    rw [degree_product na nz,← ha,coeff_sub]
    have l : (S*w).coeff (natDegree a + natDegree P) = 0 := by
      apply product_above
      have := h.balance
      have := b.2.1
      omega
    rw [l]
    rcases le with rfl|le
    · simp
    rcases b.2.2 with rfl|small
    · simp
    rw [product_above (p:=V) (q:=r) (n:=natDegree a+natDegree P) (by omega),sub_zero]
  rw [zero,zero_mul,zero_add] at hs hv
  exact ⟨c,hs,hv⟩

#print axioms Frame.multiple
end
end FiniteDrawing.FiniteZero.Thom
