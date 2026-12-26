import Mathlib.Topology.UnitInterval
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

noncomputable section
namespace SurfaceExact

abbrev DiskI := Set.Icc (0 : ℝ) 1

variable {X : Type} [TopologicalSpace X]

def IsCone (D B : Set X) : Prop :=
  ∃ f : B × DiskI → X, Continuous f ∧ Set.range f = D ∧
    (∀ x : B, f (x,1) = x.val) ∧
    ∀ x y, f x = f y ↔ x.2 = y.2 ∧ (x.2 = 0 ∨ x.1 = y.1)

structure DiskRim (B : Set X) (J K : DiskI → X) : Prop where
  contJ : Continuous J
  contK : Continuous K
  injJ : Function.Injective J
  injK : Function.Injective K
  cover : B = Set.range J ∪ Set.range K
  meet : ∀ s t, J s = K t ↔ s = t ∧ (s = 0 ∨ s = 1)

variable {D E B C : Set X} {J K L : DiskI → X}

theorem IsCone.boundary (h : IsCone D B) : B ⊆ D := by
  obtain ⟨f,_,r,e,_⟩ := h
  intro x hx
  rw [← r]
  exact ⟨(⟨x,hx⟩,1),e _⟩

theorem DiskRim.left (h : DiskRim B J K) (s : DiskI) : J s ∈ B := by
  rw [h.cover]
  exact Or.inl ⟨s,rfl⟩

theorem DiskRim.right (h : DiskRim B J K) (s : DiskI) : K s ∈ B := by
  rw [h.cover]
  exact Or.inr ⟨s,rfl⟩

theorem DiskRim.swap (h : DiskRim B J K) : DiskRim B K J := by
  refine ⟨h.contK,h.contJ,h.injK,h.injJ,h.cover.trans (Set.union_comm _ _),?_⟩
  intro s t
  rw [eq_comm,h.meet]
  constructor <;> rintro ⟨rfl,e⟩ <;> exact ⟨rfl,e⟩

theorem DiskRim.join (d : IsCone D B) (e : IsCone E C)
    (a : DiskRim B J K) (b : DiskRim C J L) (meet : D ∩ E = Set.range J) :
    DiskRim (Set.range K ∪ Set.range L) K L := by
  refine ⟨a.contK,b.contK,a.injK,b.injK,rfl,?_⟩
  intro s t
  constructor
  · intro eq
    have int : K s ∈ D ∩ E := ⟨d.boundary (a.right s),eq.symm ▸ e.boundary (b.right t)⟩
    rw [meet] at int
    obtain ⟨u,hu⟩ := int
    obtain ⟨rfl,ends⟩ := (a.meet _ _).mp hu
    exact ⟨((b.meet _ _).mp (hu.trans eq)).1,ends⟩
  · rintro ⟨rfl,ends⟩
    exact ((a.meet _ _).mpr ⟨rfl,ends⟩).symm.trans ((b.meet _ _).mpr ⟨rfl,ends⟩)

namespace Disk

abbrev Square := DiskI × DiskI
abbrev Patches := Square ⊕ Square

theorem descend {A Y Z : Type} [TopologicalSpace A] [CompactSpace A]
    [TopologicalSpace Y] [T2Space Y] [TopologicalSpace Z] {f : A → Y} {g : A → Z}
    (cf : Continuous f) (cg : Continuous g) (onto : Function.Surjective f)
    (same : ∀ x y, f x = f y → g x = g y) :
    ∃ h : Y → Z, Continuous h ∧ ∀ x, h (f x) = g x := by
  choose r hr using (show ∀ y, ∃ x, f x = y from onto)
  let h := g ∘ r
  have eq (x : A) : h (f x) = g x := same _ _ (hr _)
  refine ⟨h,?_,eq⟩
  apply (cf.isClosedMap.isQuotientMap cf onto).continuous_iff.mpr
  rwa [show h ∘ f = g from funext eq]

end Disk
end SurfaceExact
