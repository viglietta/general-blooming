import SurfaceSegmentLaw
import SurfaceTour
import DiskTour
import DiskSphere

noncomputable section
namespace SurfaceExact
open Set
open scoped Classical
set_option maxHeartbeats 1300000
set_option maxRecDepth 5500

variable {V E F : Type}
variable {ends : E → Finset V} {sides : E → Finset F}

namespace Chart
variable {X : Type} [TopologicalSpace X] {W : Set X}

def mass (P : Finset E) (a : Flag ends sides) (u : R3) :=
  u.1 + if a.e ∈ P then u.2.1 else 0

theorem inside_iff (P : Finset E) (a : Flag ends sides) {u : R3} (h : valid u) :
    inside P a u ↔ 1/2 ≤ mass P a u := by
  by_cases e : a.e ∈ P
  · rw [inside,ite_eq_left e,mass,ite_eq_left e]
    constructor <;> intro h' <;> linarith [h.2.2.2]
  simp [inside,mass,e]

theorem rimAt_iff (P : Finset E) (a : Flag ends sides) {u : R3} (h : valid u) :
    rimAt P P a u ↔ mass P a u = 1/2 := by
  by_cases e : a.e ∈ P
  · simp [rimAt,mass,e]
    constructor <;> intro h' <;> linarith [h.2.2.2]
  simp [rimAt,mass,e]

theorem mass_flip {P Q : Finset E} (t : ∀ e, e ∈ P ↔ e ∉ Q)
    (a : Flag ends sides) {u : R3} (h : valid u) :
    mass P a u + mass Q a.swap (flip u) = 1 := by
  by_cases e : a.e ∈ Q <;> simp [mass,flip,Flag.swap,t,e] <;> linarith [h.2.2.2]

variable (c : Chart ends sides W)

theorem mass_eq (P : Finset E) (a b : Flag ends sides)
    {u v : R3} (hu : valid u) (hv : valid v) (e : c.point a u = c.point b v) :
    mass P a u = mass P b v := by
  obtain ⟨rfl,_,he,_⟩ := (c.eq a b _ _ hu hv).mp e
  rcases hu.2.1.eq_or_lt with k|k
  · simp [mass,← k]
  simp [mass,he k]

variable [Fintype V]

theorem zone_iff (P : Finset E) (a : Flag ends sides) {u : R3} (hu : valid u) :
    c.point a u ∈ c.zone P Finset.univ ↔ 1/2 ≤ mass P a u := by
  constructor
  · rintro ⟨b,_,v,hv,w,e⟩
    rw [← c.mass_eq P b a hv hu e]
    exact (inside_iff P b hv).mp w
  exact fun k => ⟨a,Finset.mem_univ _,u,hu,(inside_iff P a hu).mpr k,rfl⟩

theorem rim_iff (P : Finset E) (a : Flag ends sides) {u : R3} (hu : valid u) :
    c.point a u ∈ c.rim P Finset.univ P ↔ mass P a u = 1/2 := by
  constructor
  · rintro ⟨b,_,v,hv,w,e⟩
    rw [← c.mass_eq P b a hv hu e]
    exact (rimAt_iff P b hv).mp w
  exact fun k => ⟨a,Finset.mem_univ _,u,hu,(rimAt_iff P a hu).mpr k,rfl⟩

theorem zone_sub (P : Finset E) : c.zone P Finset.univ ⊆ W := by
  rintro _ ⟨a,_,u,h,_,rfl⟩
  exact (c.cover _).mpr ⟨a,u,h,rfl⟩

theorem rim_sub (P : Finset E) : c.rim P Finset.univ P ⊆ W := by
  rintro _ ⟨a,_,u,h,_,rfl⟩
  exact (c.cover _).mpr ⟨a,u,h,rfl⟩

variable [Fintype F]

theorem zones {P Q : Finset E} (t : ∀ e, e ∈ P ↔ e ∉ Q) :
    c.zone P Finset.univ ∪ c.swap.zone Q Finset.univ = W ∧
    c.zone P Finset.univ ∩ c.swap.zone Q Finset.univ = c.rim P Finset.univ P ∧
    c.rim P Finset.univ P = c.swap.rim Q Finset.univ Q := by
  have fin (a : Flag ends sides) (u : R3) :
      c.swap.point a.swap (flip u) = c.point a u := rfl
  refine ⟨Subset.antisymm (union_subset (c.zone_sub P) (c.swap.zone_sub Q)) ?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨a,u,h,rfl⟩ := (c.cover p).mp hp
    have e := c.swap.zone_iff Q a.swap (valid_flip h)
    rw [fin] at e
    rw [mem_union,c.zone_iff P a h,e]
    by_cases k : 1/2 ≤ mass P a u
    · exact Or.inl k
    exact Or.inr (by linarith [mass_flip t a h])
  · ext p
    by_cases hp : p ∈ W
    · obtain ⟨a,u,h,rfl⟩ := (c.cover p).mp hp
      have e := c.swap.zone_iff Q a.swap (valid_flip h)
      rw [fin] at e
      rw [mem_inter_iff,c.zone_iff P a h,e,c.rim_iff P a h]
      constructor
      · rintro ⟨l,r⟩; linarith [mass_flip t a h]
      intro k
      exact ⟨k.ge,by linarith [mass_flip t a h]⟩
    exact iff_of_false (fun h => hp (c.zone_sub P h.1)) (fun h => hp (c.rim_sub P h))
  ext p
  by_cases hp : p ∈ W
  · obtain ⟨a,u,h,rfl⟩ := (c.cover p).mp hp
    have e := c.swap.rim_iff Q a.swap (valid_flip h)
    rw [fin] at e
    rw [c.rim_iff P a h,e]
    constructor <;> intro k <;> linarith [mass_flip t a h]
  exact iff_of_false (fun h => hp (c.rim_sub P h)) (fun h => hp (c.swap.rim_sub Q h))

variable [Fintype E]

theorem circle [Nonempty F] {P : Finset E} (H : Atlas ends sides)
    (g : Grown ends Finset.univ P) :
    ∃ J K, DiskRim (c.rim P Finset.univ P) J K := by
  obtain ⟨x,e,h,k⟩ := H.everyF (Classical.arbitrary F)
  let a : Flag ends sides := ⟨x,e,_,h,k⟩
  let b := (H.cross P).next a
  have ne : a ≠ b := (H.cross P).ne a
  have ab : Flag.across P a b := (H.cross P).pair a
  obtain ⟨l,t⟩ := H.tour g (Finset.mem_univ a.x) ne ab
  have sat : Saturated ends P Finset.univ P := ⟨fun _ e => e,fun _ e _ => e⟩
  have s := c.segments H.ends2 sat (Finset.Subset.refl P) (Finset.Subset.refl P)
    (fun _ => True) (by simp)
  rw [rim_eq]
  exact s.rim H t ne ab

theorem paired [Nonempty F] [T2Space X] {P Q : Finset E}
    (H : Atlas ends sides) (g : Grown ends Finset.univ P)
    (t : ∀ e, e ∈ P ↔ e ∉ Q)
    (d : IsCone (c.zone P Finset.univ) (c.rim P Finset.univ P))
    (e : IsCone (c.swap.zone Q Finset.univ) (c.swap.rim Q Finset.univ Q)) :
    Nonempty (Metric.sphere (0 : R3) 1 ≃ₜ W) := by
  obtain ⟨join,meet,boundary⟩ := c.zones t
  obtain ⟨J,K,r⟩ := c.circle H g
  rw [← boundary] at e
  exact (d.sphere e r meet).map fun f => f.trans (Homeomorph.setCongr join)

end Chart
end SurfaceExact
