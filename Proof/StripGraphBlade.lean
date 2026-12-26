import StripGraphDrift

noncomputable section
namespace FreeNet.Distributed.Twelve.Hinge.Graph
open SaddleShell SaddleShell.ActualFaces SaddleMount GuardChord
open Travel
open scoped Classical
set_option maxHeartbeats 520000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 512

variable {r : ℝ} {C : Set Point} {L G : Line}


theorem carried {T : Set Point} (cv : Convex ℝ T) (e : Carrier) :
    Convex ℝ (e.f ⁻¹' T) := by
  intro x hx y hy a b ha hb h
  change e.f (a • x + b • y) ∈ T
  rw [show a • x + b • y = x + b • (y-x) by rw [show a = 1-b by linarith];module,
    e.isom.affine,show e.f x + b • (e.f y - e.f x) = a • e.f x + b • e.f y by
      rw [show a = 1-b by linarith];module]
  exact cv hx hy ha hb h

theorem flat {T : Set Point} (p : PlanarFace T) (e : Carrier) : PlanarFace (e.f ⁻¹' T) := by
  obtain ⟨x,y,h,q⟩ := p
  refine ⟨e.f.symm x,e.f.symm y,e.f.symm.injective.ne h,fun a ha => ?_⟩
  rw [← e.isom a _,← e.isom a (e.f.symm y),Homeomorph.apply_symm_apply,Homeomorph.apply_symm_apply]
  exact q _ ha

theorem blade {J : Type} {D : FreeNet.Distributed.Twelve.Strip r J} (K : D.Polygon)
    (cv : Convex ℝ C) (plane : PlanarFace C) (h : gentle L) (e : Carrier)
    (near : ∀ x ∈ K.poly.verts, ∃ y ∈ C, gap (e.f (L.map x)) y ≤ r^142) :
    ∃ f, AffineBlade f ∧
      (∀ x ∈ convexHull ℝ (K.G : Set XY), f x ∈ relativeInterior C) ∧
      ∀ x, ‖x‖ ≤ GuardChord.reach r → gap (f x) (e.f (L.map x)) ≤ r^51/2 := by
  have matchV : ∀ x ∈ K.poly.verts, ∃ y ∈ strip (e.f ⁻¹' C) L r, ‖x-y‖ < r^141 := by
    intro x hx
    obtain ⟨y,m,hg⟩ := near x hx
    apply witness D.small h (p:=e.f.symm y)
    · simpa only [Set.mem_preimage,Homeomorph.apply_symm_apply] using m
    · rwa [← preserve e.isom,Homeomorph.apply_symm_apply]
  obtain ⟨z,d,b,k⟩ := K.inset_disk (band (carried cv e) L r) matchV
  obtain ⟨G,q⟩ := line (flat plane e) (pow_pos D.small.pos 41) (z:=z)
    (by intro x hx; obtain ⟨v,hv,_⟩ := d hx; exact ⟨v,hv⟩)
  refine ⟨fun x => e.f (G.map (Inset.contract z (r^100) x)),?_,?_,?_⟩
  · intro x y w a
    dsimp only
    rw [Inset.affine,G.aff,e.isom.affine]
  · intro x hx
    have w := section_inside q e (k x hx)
    rwa [Set.image_preimage_eq C e.f.surjective] at w
  · intro x hx
    rw [preserve e.isom]
    exact projected D.small h q d b x hx

#print axioms blade
end FreeNet.Distributed.Twelve.Hinge.Graph
end
