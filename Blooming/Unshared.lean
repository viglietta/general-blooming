import OnlyFront
import PolygonOrthoLeaf

noncomputable section
namespace FreeNet
open SaddleShell SaddleKin Set
open SaddlePolygon.Ortho (leaf place_start setAngle)

theorem go_back {S : Set Plane} {p : Plane} (hp : p ∈ interior S) (q : Plane) :
    ∃ t < (0:ℝ), SaddlePolygon.Ortho.mix p q t ∈ S := by
  let f := SaddlePolygon.Ortho.mix p q
  have hc : Continuous f := by unfold f SaddlePolygon.Ortho.mix; fun_prop
  have hf : f 0 = p := by simp [f,SaddlePolygon.Ortho.mix]
  have h : f ⁻¹' S ∈ nhds (0:ℝ) := hc.continuousAt.preimage_mem_nhds
    (show S ∈ nhds (f 0) from hf.symm ▸ mem_interior_iff_mem_nhds.mp hp)
  obtain ⟨δ,hδ,e⟩ := Metric.mem_nhds_iff.mp h
  refine ⟨-δ/2,by linarith,e ?_⟩
  rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_lt]
  constructor <;> linarith

variable {E V : Type} [Fintype E] [Fintype V]
variable {G : Network E V} {j₀ : V} {a : E → Bool}
variable {H : Ports (Pin E V)} {μ : ℝ} {F : Family H μ} {C : Cuts F}
variable {i : Pin E V}

theorem start_affine (G : Network E V) (a : E → Bool) (i : Pin E V) (p q : Plane) (t : ℝ) :
    let f := fun u : Plane => coords (moved ((rig E V).angles (G.start a)) i u.1 u.2)
    f (SaddlePolygon.Ortho.mix p q t) = mix3 (f p) (f q) t := by
  intro f
  unfold f
  rw [← place_start G a i p,← place_start G a i q,← place_start,← Placement.affine]
  apply congrArg
  simp only [SaddlePolygon.Ortho.Slice.front,(leaf i).chart.affine]
  simp only [
    SaddlePolygon.Ortho.mix,mix3,mul_zero,add_zero]

theorem Fitted.unshared (B : Fitted G j₀ a C) (p : C.Mark (some i))
    {y z : ℝ} (h : labelAt a G p y z) (hi : (y,z) ∈ interior (onLeaf G j₀ i)) :
    C.Only p.home ⟨some i,.front⟩ := by
  apply Cuts.only_front p h.1
  rw [B.fronts,show p.home = _ from h.2]
  rintro _ ⟨q,hq,rfl⟩
  obtain ⟨t,ht,hb⟩ := go_back hi q
  exact ⟨t,ht,SaddlePolygon.Ortho.mix (y,z) q t,hb,start_affine G a i (y,z) q t⟩

end FreeNet
