import SolverSampleLine

noncomputable section
namespace TriangleTree.FanSample
open SaddleKin Crossing
open scoped Classical
set_option maxHeartbeats 420000
set_option synthInstance.maxSize 512

namespace Chart

variable {m : ℕ} (C : Chart m) {i j : Fin (m+1)} {x y : Weights}

theorem boundary (lt : i < j) (u : 0 ≤ x.b) (v : 0 ≤ y.b) (w : y.a + y.b ≤ 1)
    (e : (C.chain.face i).atPoint x = (C.chain.face j).atPoint y) :
    x.b = 0 ∧ 1-y.a-y.b = 0 ∧ y.b * area C.side C.apex (C.sample i) (C.before j) = 0 := by
  have a := congrArg (C.test (C.sample i)) e
  rw [C.expand,C.expand,C.diagonal,mul_zero,add_zero] at a
  have b := mul_nonpos_of_nonneg_of_nonpos u (C.behind i).le
  have c := mul_nonneg v (C.sign_test lt)
  have d := mul_nonneg (by linarith only [w] : 0 ≤ 1-y.a-y.b) (C.turn _ _ lt).le
  have f : x.b * area C.side C.apex (C.sample i) (C.before i) = 0 := by linarith only [a,b,c,d]
  have g : (1-y.a-y.b) * area C.side C.apex (C.sample i) (C.sample j) = 0 := by
    linarith only [a,b,c,d]
  exact ⟨(mul_eq_zero.mp f).resolve_right (C.behind i).ne,
    (mul_eq_zero.mp g).resolve_right (C.turn _ _ lt).ne',by linarith only [a,b,c,d]⟩

theorem contact (lt : i < j) (u : 0 ≤ x.b) (v : 0 ≤ y.b) (w : y.a + y.b ≤ 1) :
    (C.chain.face i).atPoint x = (C.chain.face j).atPoint y ↔
      x.b = 0 ∧ 1-y.a-y.b = 0 ∧ x.a = y.a ∧ (y.b = 0 ∨ j.val = i.val + 1) := by
  constructor
  · intro e
    obtain ⟨a,b,c⟩ := C.boundary lt u v w e
    have f := congrArg (C.test C.pivot) e
    rw [C.expand,C.expand,b,a,zero_mul,zero_add,sub_zero,zero_mul,add_zero] at f
    refine ⟨a,b,?_⟩
    rcases C.following lt with ⟨len,h⟩|g
    · rw [h] at f
      have k := mul_right_cancel₀ (C.root i).ne' f
      exact ⟨by linarith only [k,b],Or.inr len⟩
    have t := (mul_eq_zero.mp c).resolve_right g.ne'
    rw [t,zero_mul] at f
    have k := (mul_eq_zero.mp f).resolve_right (C.root i).ne'
    exact ⟨by linarith only [k,b,t],Or.inl t⟩
  rintro ⟨a,b,c,t⟩
  change (C.triangle i).atPoint x = (C.triangle j).atPoint y
  simp only [triangle,Face.atPoint,a,b,c,zero_smul,add_zero,sub_zero]
  rw [show 1-y.a = y.b by linarith only [b]]
  rcases t with z|z
  · rw [z,zero_smul,zero_smul]
  have h : C.before j = C.sample i := by
    induction j using Fin.cases with
    | zero => exact (Nat.succ_ne_zero i.val z.symm).elim
    | succ k =>
      rw [C.before_succ,show k.castSucc = i from Fin.ext (Nat.succ.inj z)]
  rw [h]

theorem safe : Safe C.chain.face := by
  intro i j h x y a _ b _ e
  rcases lt_or_gt_of_ne h with l|l
  · exact a.1.ne' (C.boundary l a.1.le b.1.le b.2.le e).1
  exact b.1.ne' (C.boundary l b.1.le a.1.le a.2.le e.symm).1

#print axioms contact
#print axioms safe
end Chart

end TriangleTree.FanSample
