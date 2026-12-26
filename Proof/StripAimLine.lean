import StripAimTurn

noncomputable section
namespace FreeNet.Distributed.Twelve.Hinge
open SaddleKin SaddleMount SaddleMount.DividerPose DividerTree DividerSpine
open SaddleShell
open scoped Classical
set_option maxHeartbeats 600000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 512

variable {U : Type} [TopologicalSpace U]

namespace Align
open Travel SaddleMount.Strip.Positive
variable {p q v w : V} {ε M : ℝ}

def allowance (ε m R M : ℝ) := 4*(R+M)*(4*ε/m)+ε

theorem direct {p q p' q' : Point} {m R : ℝ} (pos : 0 < m)
    (small : 4*ε ≤ m) (far : m ≤ gap q p) (radius : rad p ≤ M)
    (a : gap p' p ≤ ε) (b : gap q' q ≤ ε) :
    ∃ c : Carrier, c.f p = p' ∧ (∃ s : ℝ, c.f q = p'+s • (q'-p')) ∧
      ∀ x, rad x ≤ R → gap (c.f x) x ≤ allowance ε m R M := by
  let v := sub (Frame.xyz q) (Frame.xyz p)
  let w := sub (Frame.xyz q') (Frame.xyz p')
  have ep := (nn _ _).trans a
  have d : sep v w ≤ 2*ε := by
    rw [sep_comm]
    exact (minus _ _ _ _).trans ((add_le_add b a).trans_eq (two_mul _).symm)
  have f : m ≤ len v := far
  have hp : 0 < len v := pos.trans_le f
  have hw : 0 < len w := by linarith only [d,pos,small,f,norm_diff v w]
  have z : sep (SaddleKin.normalized v) (SaddleKin.normalized w) ≤ 4*ε/m := by
    rw [le_div_iff₀ pos,mul_comm]
    apply (mul_le_mul_of_nonneg_right f (sep_nonneg _ _)).trans
    linarith only [normalize_bound hp hw,d]
  obtain ⟨c,c0,cv,ca⟩ := turn (normalizes hp) (normalizes hw) (z.trans (by
    rw [div_le_iff₀ pos,one_mul];exact small))
  obtain ⟨t,h₀,h₁,h₂⟩ := recenter (p:=p) (q:=p') c c0 cv _ (sep_nonneg _ _) ca
  refine ⟨t,h₀,⟨len v/len w,?_⟩,?_⟩
  · have e : p + len v • ((p+coords (SaddleKin.normalized v))-p) = q := by
      rw [add_sub_cancel_left]
      have h : len v • coords (SaddleKin.normalized v) = q-p := congrArg coords (scaled_normal hp)
      rw [h,add_sub_cancel]
    have l := t.isom.affine p (p+coords (SaddleKin.normalized v)) p (len v)
    rw [e,h₁,h₀,add_sub_cancel_left] at l
    rw [l]
    congr 1
    have h : len w • coords (SaddleKin.normalized w) = q'-p' := congrArg coords (scaled_normal hw)
    rw [← h,smul_smul,div_mul_cancel₀ _ hw.ne']
  · intro x hx
    apply (h₂ x).trans
    have j : 0 ≤ M := (nonneg _).trans radius
    have k : 0 ≤ R := (nonneg _).trans hx
    unfold allowance
    have ab := sep_nonneg (SaddleKin.normalized v) (SaddleKin.normalized w)
    gcongr

theorem sewn_all {p q : Point} (A B : Placement U) (e : ∀ t, A.f t p = B.f t p)
    (f : ∀ t, A.f t q = B.f t q) (s : ℝ) (t : U) :
    A.f t (p+s • (q-p)) = B.f t (p+s • (q-p)) := by
  rw [(A.rigid t).affine,(B.rigid t).affine,e,f]

end Align
end FreeNet.Distributed.Twelve.Hinge
end
