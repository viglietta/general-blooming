import StripGraphReach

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
open Travel SaddleShell.ActualFaces

theorem centre_zero {K : Set SaddlePolygon.Point} (full : (interior K).Nonempty)
    {m : SaddlePolygon.Point → Point} (g : AffineBlade m)
    {f : Point → ℝ} (lin : Line f) (onK : ∀ x ∈ K, f (m x) = 0) :
    f (m (0,0)) = 0 := by
  obtain ⟨p,hp⟩ := full
  let a := fun t : ℝ => p + t • ((0,0)-p)
  have c : Continuous a := by unfold a;fun_prop
  have h := (isOpen_interior.preimage c).mem_nhds
    (show (0:ℝ) ∈ a ⁻¹' interior K by simpa [a] using hp)
  obtain ⟨δ,d,e⟩ := Metric.mem_nhds_iff.mp h
  have y : a (δ/2) ∈ interior K := e (by
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos (by positivity : 0 < δ/2)]
    linarith)
  have w := onK _ (interior_subset y)
  rw [show m (a (δ/2)) = mix3 (m p) (m (0,0)) (δ/2) by
    unfold a
    rw [g]
    ext <;> simp [mix3] <;> ring,lin,onK _ (interior_subset hp),mul_zero,zero_add] at w
  exact (mul_eq_zero.mp w).resolve_left (by positivity)

theorem last_radius {F : Redirect Z S a u} {R M δ : ℝ} (h : F.Budget R M δ)
    (t : U) (p : Point) :
    rad (F.localPose t (.inl Z.D.leftHub) p) ≤ rad p + 2*M := by
  have e : Z.link (.inl none) (.inr (.inl Z.D.leftHub)) := Z.D.left_hub.symm
  obtain ⟨o,b,m⟩ := h.anchor _ _ e
  have eq : F.flight.root.f t = (F.sheet (.inl none)).f t := by
    ext x
    all_goals rw [F.root]
  rw [localPose,Homeomorph.trans_apply,eq]
  apply (drift _ _ (m t) p).trans
  linarith

theorem stationary {F : Redirect Z S a u} (t : U) (b : Blade I)
    {C : Set Point} {m : SaddlePolygon.Point → Point} (g : AffineBlade m)
    (inside : ∀ x ∈ Front.blade Z S b, m x ∈ relativeInterior C)
    {f : Point → ℝ} (lin : Line f) (land : ∀ x ∈ C, f (F.localPose t b x) = 0) :
    f (F.localPose t b (m (0,0))) = 0 := by
  have full : (interior (Front.blade Z S b)).Nonempty := by
    rcases b with l|k
    · exact ((Z.board S).bladeL l).poly.full
    · exact ((Z.board S).bladeR k).poly.full
  exact centre_zero full (g.after (F.local_rigid t b)) lin
    (fun x h => land _ (member (inside x h)))

end Redirect
end FreeNet.Distributed.Twelve.Hinge
end
