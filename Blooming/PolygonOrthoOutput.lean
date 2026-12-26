import PolygonOrthoLeaf

noncomputable section
namespace SaddlePolygon.Ortho
open Boundary FreeNet
open SaddleKin (coords)
open SaddleShell (cell)

variable {E V : Type} [Fintype E] [Fintype V]

abbrev basePoly (E V : Type) [Fintype E] [Fintype V] :=
  (base E V).chart.convert (Root.poly E V)

def baseStart (l : Root.Label E V) := (base E V).chart.start (Root.poly E V) (Root.first l)

abbrev Slots (E V : Type) [Fintype E] [Fintype V] := (basePoly E V).Index (baseStart none)

def baseIndex (l : Root.Label E V) : Slots E V :=
  ((basePoly E V).labels (baseStart none)).symm (baseStart l)

theorem sides (E V : Type) [Fintype E] [Fintype V] :
    (basePoly E V).n (baseStart none) + 1 = 2*(Fintype.card (Pin E V)+1) := by
  rw [Outline.size,basePoly,Chart.size,Root.card]

theorem baseIndex_inj : Function.Injective (baseIndex (E:=E) (V:=V)) := by
  intro l k eq
  have h := ((basePoly E V).labels (baseStart none)).symm.injective eq
  have t := (base E V).chart.faithful (Root.poly E V) h
  have e : Root.first l = Root.first k := by
    split at t
    · exact t
    · simpa using congrArg (Root.poly E V).prev t
  apply Root.label_injective
  unfold Root.label
  rw [e]

theorem spare_zero (E V : Type) [Fintype E] [Fintype V] :
    baseIndex (E:=E) (V:=V) none = 0 := by
  apply ((basePoly E V).labels (baseStart none)).injective
  rw [baseIndex,Equiv.apply_symm_apply,Outline.labels_zero]

theorem base_segment (l : Root.Label E V) (u : ℝ) :
    mix (baseStart l).val ((basePoly E V).next (baseStart l)).val ((base E V).chart.param u) =
      (base E V).chart.f (Root.point l u) := by
  rw [baseStart,Chart.segment,Root.first_val,Root.second_val,Root.point_mix]
  rfl

theorem base_front (l : Root.Label E V) {μ : ℝ} (m : (basePoly E V).Margin μ)
    (s : (basePoly E V).Vertex → ℝ) (u : ℝ) :
    ((basePoly E V).namedCorners (baseStart none) m s).edge (baseIndex l)
      ((base E V).chart.param u) 0 = (base E V).front (Root.point l u) := by
  rw [Outline.namedEdge,Outline.labels_next,baseIndex,Equiv.apply_symm_apply]
  unfold Slice.front
  rw [← base_segment]
  rfl

theorem base_membership (s : (basePoly E V).Vertex → ℝ) (p : Point) :
    (base E V).front p ∈ cell ((basePoly E V).namedSide (baseStart none) s) ↔ p ∈ root E V := by
  unfold Slice.front
  rw [Outline.namedFront]
  constructor
  · rintro ⟨q,hq,e⟩
    exact (base E V).chart.inj e ▸ hq
  · exact fun h => ⟨p,h,rfl⟩

variable (G : Network E V) (j₀ : V) (i : Pin E V)
variable (P : Outline (onLeaf G j₀ i))

abbrev bladePoly := (leaf i).chart.convert P
def leafStart := (leaf i).chart.start P (Root.blade G j₀ i P)

def leafParam (i : Pin E V) (u : ℝ) := (leaf i).chart.param (Root.leafParam i u)

def seam (i : Pin E V) (u : ℝ) : Point := (Root.along i u,(Root.pin i (Root.along i u)).z)

theorem leaf_segment (u : ℝ) :
    mix (leafStart G j₀ i P).val ((bladePoly G j₀ i P).next (leafStart G j₀ i P)).val
      (leafParam i u) = (leaf i).chart.f (seam i u) := by
  have h := (Root.leaf_ends G j₀ i P).choose_spec
  rw [leafStart,leafParam,Chart.segment,Root.blade,h.1,h.2]
  apply congrArg
  have e := Root.segment_affine (Root.center i) (Root.leafLine i) (Root.leafParam i u)
  rw [Root.along_eq,Root.pin_height] at e
  exact congrArg (fun q : Pt => (q.1,q.2.1)) e

theorem blade_front {μ : ℝ} (m : (bladePoly G j₀ i P).Margin μ)
    (s : (bladePoly G j₀ i P).Vertex → ℝ) (u : ℝ) :
    ((bladePoly G j₀ i P).namedCorners (leafStart G j₀ i P) m s).edge 0
      (leafParam i u) 0 = (leaf i).front (seam i u) := by
  rw [Outline.namedEdge,Outline.labels_next,Outline.labels_zero]
  unfold Slice.front
  rw [← leaf_segment G j₀ i P]
  rfl

theorem match_front {μ : ℝ} (m : (bladePoly G j₀ i P).Margin μ)
    (r : (basePoly E V).Margin μ) (s : (bladePoly G j₀ i P).Vertex → ℝ)
    (t : (basePoly E V).Vertex → ℝ) (x : Pin E V → ℝ) (u : ℝ) :
    (setAngle i (incl x i)).f
        (((bladePoly G j₀ i P).namedCorners (leafStart G j₀ i P) m s).edge 0 (leafParam i u) 0) =
      (base E V).place.f (((basePoly E V).namedCorners (baseStart none) r t).edge
        (baseIndex (some i)) ((base E V).chart.param u) 0) := by
  rw [blade_front,base_front,place_motion,Slice.place_front]
  exact congrArg coords (Root.joined _ _ _)

theorem leaf_set (s : (bladePoly G j₀ i P).Vertex → ℝ) (x : Pin E V → ℝ) :
    (setAngle i (incl x i)).f '' {v : Pt | v ∈ cell ((bladePoly G j₀ i P).namedSide
      (leafStart G j₀ i P) s) ∧ v.2.2 = 0} = front G j₀ (asSpin x) i := by
  ext v
  constructor
  · rintro ⟨⟨a,b,c⟩,⟨h,hc⟩,rfl⟩
    change c = 0 at hc
    subst c
    obtain ⟨p,hp,e⟩ := ((bladePoly G j₀ i P).namedFront (leafStart G j₀ i P) s (a,b)).mp h
    refine ⟨p,hp,?_⟩
    change coords (moved (asSpin x) i p.1 p.2) = _
    rw [← place_motion x i p,Slice.front,e]
  · rintro ⟨p,hp,rfl⟩
    refine ⟨(leaf i).front p,⟨?_,rfl⟩,place_motion _ _ _⟩
    unfold Slice.front
    rw [Outline.namedFront]
    exact ⟨p,hp,rfl⟩

#print axioms SaddlePolygon.Ortho.match_front
#print axioms SaddlePolygon.Ortho.leaf_set
#print axioms SaddlePolygon.Ortho.baseIndex_inj

end SaddlePolygon.Ortho
