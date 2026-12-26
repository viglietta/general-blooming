import PolygonOrthoFit

noncomputable section
namespace SaddlePolygon.Ortho
open Boundary FreeNet
variable {E V : Type} [Fintype E] [Fintype V]
variable (G : Network E V) (j₀ : V)
abbrev Outlines := ∀ i : Pin E V, Outline (onLeaf G j₀ i)
variable (A : Outlines G j₀)

def outlines : Outlines G j₀ := fun i => (Boundary.leaf G j₀ i).choose

structure Scale (μ : ℝ) : Prop where
  root : (basePoly E V).Margin μ
  blade : ∀ i, (bladePoly G j₀ i (A i)).Margin μ
  far : 100*μ < (rho E V)^47

theorem qualitative :
    ∃ δ > (0:ℝ), ∀ μ ∈ Set.Ioc (0:ℝ) δ, Scale G j₀ A μ := by
  obtain ⟨d,dp,base_ok⟩ := (basePoly E V).tolerance
  choose e positive ok using fun i => (bladePoly G j₀ i (A i)).tolerance
  obtain ⟨k,_,least⟩ := Finset.exists_min_image Finset.univ e
    ⟨Sum.inl L.s,Finset.mem_univ _⟩
  have pos := pow_pos (tiny E V).pos 47
  refine ⟨min d (min (e k) ((rho E V)^47/200)),lt_min dp (lt_min (positive k)
    (by positivity)),?_⟩
  intro μ h
  obtain ⟨a,b⟩ := le_min_iff.mp h.2
  obtain ⟨c,f⟩ := le_min_iff.mp b
  exact ⟨base_ok μ ⟨h.1,a⟩,fun i => ok i μ ⟨h.1,c.trans (least i (Finset.mem_univ i))⟩,
    by linarith⟩

theorem common : ∃ μ : ℝ, Scale G j₀ A μ := by
  obtain ⟨d,h,e⟩ := qualitative G j₀ A
  exact ⟨d,e d ⟨h,le_rfl⟩⟩

#print axioms SaddlePolygon.Ortho.qualitative
#print axioms SaddlePolygon.Ortho.common
end SaddlePolygon.Ortho
