import DividerPoseSafeTube

noncomputable section
namespace FreeNet.Distributed.Twelve
open SaddleKin SaddleMount.DividerPose
open scoped Classical
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 512
variable {r D₀ : ℝ} {n : ℕ} {I : SingleCut.Instance n}
variable (Z : Scheme I) (S : Twelve.Scale I r D₀)
open SaddleShell (sqDist)

namespace Scheme

structure Gap (η : ℝ) (a : Angles I) (q : Blade I → ℝ) : Prop where
  pos : 0 < η
  apart : ∀ i j, Z.Apart S a η q i j
  dock : ∀ i, Z.Docked S a η q i

namespace Gap

variable {Z S} {η : ℝ} {a : Angles I} {q : Blade I → ℝ}

theorem foot (H : Z.Gap S η a q) (i : Tile I) (ne : i ≠ root I)
    (P : SaddleShell.Point) (hp : P ∈ (Z.base S none).foot (Z.spare S))
    (x : SaddlePolygon.Point) (hx : x ∈ Z.zone S i) :
    η^2 ≤ sqDist P (Z.shifted S a q i x) := by
  rw [← S.dock.rigid,sqDist,Z.spare_zero S hp]
  have e := H.dock i ne x hx
  generalize S.dock.basis (Z.shifted S a q i x) = Y at *
  have h : η^2 ≤ (0 - Y.1)^2 := pow_le_pow_left₀ H.pos.le (by linarith only [e]) _
  linarith only [h,sq_nonneg ((S.dock.basis P).2.1 - Y.2.1),
    sq_nonneg ((S.dock.basis P).2.2 - Y.2.2)]

theorem clear (H : Z.Gap S η a q) : Front.Clear Z S a (Front.spin Z S q) := by
  intro i j ne x hx y hy eq
  have g := H.apart (.inr i) (.inr j) (by simpa using ne) (by simp [link])
    (by simp [link]) x hx y hy
  rw [Z.shifted_blade,Z.shifted_blade,eq] at g
  simp only [sqDist,sub_self,zero_pow (by decide : 2 ≠ 0),add_zero] at g
  exact (pow_pos H.pos 2).not_ge g

theorem shrink (H : Z.Gap S η a q) {ε : ℝ} (he : 0 < ε) (h : ε ≤ η) :
    Z.Gap S ε a q where
  pos := he
  apart i j ne f g x hx y hy :=
    (pow_le_pow_left₀ he.le h 2).trans (H.apart i j ne f g x hx y hy)
  dock i ne x hx := (H.dock i ne x hx).trans (neg_le_neg h)

end Gap

structure Route (A : ℝ → Angles I) where
  K : Set (Blade I → ℝ)
  compact : IsCompact K
  stage : ∀ q ∈ K, Front.Stage Z S q
  start : Front.dial r (home I) ∈ K
  stop : Front.finish Z S ∈ K
  path : I.canReverse → JoinedIn K (Front.dial r (home I)) (Front.finish Z S)
  η : ℝ
  pos : 0 < η
  gap : ∀ σ, |σ| ≤ η → ∀ q ∈ K, Z.Gap S η (A σ) q

theorem route {A : ℝ → Angles I} (at0 : A 0 = rest I)
    (hs : ∀ j < 2*groups I, Continuous fun t => (A t).sn j)
    (hc : ∀ j < 2*groups I, Continuous fun t => (A t).cs j) :
    Nonempty (Z.Route S A) := by
  obtain ⟨K,hk,ok,start,stop,p⟩ := Front.compact_route Z S
  obtain ⟨η,hη,g⟩ := Z.clearance S hk ok at0 hs hc
  exact ⟨⟨K,hk,ok,start,stop,p,η,hη,fun σ h q m =>
    ⟨hη,(g σ h q m).1,(g σ h q m).2⟩⟩⟩

end Scheme

namespace Angles

def bends (I : SingleCut.Instance n) (c : ℕ → ℝ) (σ : ℝ) : Angles I where
  sn j := Real.sin (c j * σ)
  cs j := Real.cos (c j * σ)
  circle _ := Real.sin_sq_add_cos_sq _

theorem bends_zero (c : ℕ → ℝ) : bends I c 0 = rest I := by
  simp only [bends,rest,mul_zero,Real.sin_zero,Real.cos_zero]

theorem bending (c : ℕ → ℝ) : Nonempty (Z.Route S (bends I c)) := by
  apply Z.route S (bends_zero c)
  · intro j _
    simp only [bends]
    fun_prop
  · intro j _
    simp only [bends]
    fun_prop

end Angles

#print axioms Scheme.route
#print axioms Scheme.Gap.clear
#print axioms Scheme.Gap.foot
#print axioms Angles.bending
end FreeNet.Distributed.Twelve
