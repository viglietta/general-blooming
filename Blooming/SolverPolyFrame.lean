import SolverPolyDivide

namespace FiniteDrawing.FiniteZero.Thom
open Polynomial
noncomputable section

def Represents (P Q r w : Poly) := ∃ u : Poly, r = u*P + w*Q

structure Frame (P Q p v r w : Poly) : Prop where
  nz : p ≠ 0
  lower : r = 0 ∨ natDegree r < natDegree p
  prev : Represents P Q p v
  curr : Represents P Q r w
  det : p*w - v*r = P
  small : v = 0 ∨ natDegree v < natDegree w
  top : w ≠ 0
  balance : natDegree w + natDegree p = natDegree P
  orientation : 0 < lc P * lc p * lc w

variable {P Q p v r w a : Poly}

theorem start_frame (h : P ≠ 0) (Q : Poly) :
    ∃ r, Frame P Q P 0 r 1 := by
  obtain ⟨b,hb⟩ := divide_poly Q h
  have one : natDegree 1 = 0 := by
    simpa only [monomial_zero_one] using (mono_exact 0 (one_ne_zero : (1 : ℝ) ≠ 0)).eq
  have lead : lc 1 = 1 := by rw [lc,one]; simp
  refine ⟨Q-b*P,h,hb,⟨1,by simp⟩,⟨-b,by ring⟩,by simp,.inl rfl,one_ne_zero,
    by rw [one,zero_add],?_⟩
  rw [lead,mul_one]
  exact mul_self_pos.mpr (lc_ne h)

theorem high_sub {x y : Poly} (hx : x ≠ 0) (hy : y = 0 ∨ natDegree y < natDegree x) :
    x-y ≠ 0 ∧ natDegree (x-y) = natDegree x ∧ lc (x-y) = lc x := by
  rcases hy with rfl|lt
  · simpa using hx
  · exact ⟨sub_ne_zero.mpr (fun e => lt.ne (congrArg natDegree e.symm)),degree_top lt⟩

theorem quotient_top (hp : p ≠ 0)
    (h : a*r-p = 0 ∨ natDegree (a*r-p) < natDegree p) :
    a ≠ 0 ∧ natDegree (a*r) = natDegree p ∧ lc (a*r) = lc p := by
  have low : p-a*r = 0 ∨ natDegree (p-a*r) < natDegree p := by
    rw [← neg_sub (a*r),degree_minus,neg_eq_zero]
    exact h
  have e := high_sub hp low
  rw [sub_sub_cancel] at e
  exact ⟨fun eq => e.1 (by rw [eq,zero_mul]),e.2⟩

theorem Frame.step (h : Frame P Q p v r w) (hr : r ≠ 0)
    (ha : a*r-p = 0 ∨ natDegree (a*r-p) < natDegree r) :
    Frame P Q r w (a*r-p) (a*w-v) := by
  have lo := h.lower.resolve_left hr
  obtain ⟨na,da,la⟩ := quotient_top h.nz
    (a:=a) (r:=r) (ha.imp_right fun lt => lt.trans lo)
  rw [degree_product na hr] at da
  rw [leading_product na hr] at la
  have high : natDegree w < natDegree (a*w) := by
    rw [degree_product na h.top]
    omega
  obtain ⟨nw,dw,lw⟩ := high_sub (product_ne na h.top) (h.small.imp_right fun l => l.trans high)
  refine ⟨hr,ha,h.curr,?_,?_,.inr (high.trans_eq dw.symm),nw,?_,?_⟩
  · obtain ⟨b,hb⟩ := h.prev
    obtain ⟨c,hc⟩ := h.curr
    exact ⟨a*c-b,by rw [hb,hc]; ring⟩
  · calc
      _ = p*w-v*r := by ring
      _ = _ := h.det
  · rw [dw,degree_product na h.top]
    have := h.balance
    omega
  · rw [lw,leading_product na h.top]
    have eq : lc P * lc r * (lc a * lc w) = lc P * lc p * lc w := by
      rw [← la]
      ring
    rw [eq]
    exact h.orientation

#print axioms start_frame
#print axioms Frame.step
end
end FiniteDrawing.FiniteZero.Thom
