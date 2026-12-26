import StripLinkRadius
import StripLinkFlight

noncomputable section
namespace FreeNet.Distributed.Twelve.Hinge
open SaddleKin SaddleMount SaddleMount.DividerPose DividerTree DividerSpine
open SaddleShell
open scoped Classical
set_option maxHeartbeats 600000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 512

variable {U : Type} [TopologicalSpace U]

variable {n : ℕ} {I : SingleCut.Instance n} {r D : ℝ}
  {Z : Scheme I} {S : Scale I r D} {u : U} {a : Angles I}

namespace Redirect
open Travel

variable (F : Redirect Z S a u)

structure Budget (R M δ : ℝ) : Prop where
  nonneg : 0 ≤ M
  positive : 0 ≤ δ
  displacement : ∀ i j, Z.link i j → ∀ x, rad x ≤ R → gap ((F.shift j).f x) x ≤ δ
  anchor : ∀ i j, Z.link i j → ∃ p, rad p ≤ M ∧ ∀ t, (F.sheet j).f t p = (F.sheet i).f t p

variable {F} {R M δ : ℝ} (h : F.Budget R M δ)
include h

theorem Budget.travel (t : U) (j : Tile I) (x : Point)
    (sm : rad x + 2*(Z.grade j : ℝ)*M ≤ R) :
    gap ((F.lift j).f t x) ((F.sheet j).f t x) ≤ 2*(Z.grade j : ℝ)*δ := by
  by_cases k : j = Scheme.root I
  · subst j
    simp only [Scheme.root,lift,spine]
    rw [show ∀ p, gap p p = 0 from fun p => by
      have e := square p p
      simp [sqDist] at e
      exact e]
    exact mul_nonneg (by positivity) h.positive
  · obtain ⟨i,e⟩ := Z.predecessor j k
    have n := Z.rank e
    obtain ⟨o,b,m⟩ := h.anchor i j e
    let z := ((F.sheet i).f t).symm ((F.sheet j).f t x)
    have hy : rad z ≤ rad x + 2*M := by
      apply (drift (F.sheet i) (F.sheet j) (m t) x).trans
      linarith
    rw [←n,Nat.cast_add,Nat.cast_one] at sm
    have prev : rad z + 2*(Z.grade i : ℝ)*M ≤ R := by linarith
    have pos := h.nonneg
    have aux : 0 ≤ 2*(Z.grade i : ℝ)*M := by positivity
    have l := h.displacement i j e x (by linarith)
    have r := h.displacement i j e z (by linarith)
    have ih := Budget.travel t i z prev
    rw [F.step e,←n,Nat.cast_succ]
    apply (deviation _ _ _ _ _ _).trans
    change _ + gap ((F.lift i).f t z) ((F.sheet i).f t z) ≤ _
    linarith only [l,r,ih]
termination_by Z.grade j
decreasing_by omega

theorem Budget.blade (t : U) (b : Blade I) (x : Point)
    (sm : rad x + 2*((groups I : ℝ)+1)*M ≤ R) :
    gap ((F.lift (.inr b)).f t x) ((F.sheet (.inr b)).f t x) ≤ 2*((groups I : ℝ)+1)*δ := by
  have h₁ : Z.grade (.inr b) ≤ groups I + 1 := Nat.succ_le_succ (support_bound _)
  have h₂ : (Z.grade (.inr b) : ℝ) ≤ (groups I : ℝ)+1 := by exact_mod_cast h₁
  refine le_trans (h.travel t (.inr b) x ?_) ?_
  · exact (add_le_add_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left h₂ (by norm_num)) h.nonneg) _).trans sm
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₂ (by norm_num)) h.positive

end Redirect
end FreeNet.Distributed.Twelve.Hinge
end
