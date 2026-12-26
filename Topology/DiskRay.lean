import SurfaceSegmentCoords

noncomputable section
namespace SurfaceExact.Chart
open scoped Classical

variable {V E F : Type} {ends : E → Finset V} {sides : E → Finset F}
  {P : Finset E} {a : Flag ends sides} {u : R3} {r : ℝ}

def radial (P : Finset E) (a : Flag ends sides) (u : R3) : ℝ :=
  if a.e ∈ P then max (2*u.2.2) (u.2.1+u.2.2) else 2*(u.2.1+u.2.2)

def ray (u : R3) (r : ℝ) : R3 :=
  (1-r*(u.2.1+u.2.2),r*u.2.1,r*u.2.2)

theorem ray_one (h : valid u) : ray u 1 = u := by
  obtain ⟨x,y,z⟩ := u
  have e : x+y+z=1 := h.2.2.2
  exact Prod.ext (show (1-1*(y+z)) = x by linarith) (Prod.ext (one_mul _) (one_mul _))

theorem ray_mul (u : R3) (r s : ℝ) : ray (ray u r) s = ray u (s*r) := by
  simp only [ray,Prod.mk.injEq]
  constructor
  · ring
  · exact ⟨(mul_assoc ..).symm,(mul_assoc ..).symm⟩

theorem ray_valid (h : valid u) (hr : 0 ≤ r) (le : r*(u.2.1+u.2.2) ≤ 1) :
    valid (ray u r) :=
  ⟨sub_nonneg.mpr le,mul_nonneg hr h.2.1,mul_nonneg hr h.2.2.1,by simp only [ray]; ring⟩

theorem ray_valid_le (h : valid u) (t : DiskI) : valid (ray u t.val) :=
  ray_valid h t.property.1 ((mul_le_of_le_one_right t.property.1
    (by linarith [h.1,h.2.2.2])).trans t.property.2)

theorem radial_scale (P : Finset E) (a : Flag ends sides) (u : R3) (hr : 0 ≤ r) :
    radial P a (ray u r) = r * radial P a u := by
  by_cases h : a.e ∈ P
  · simp only [radial,h,ite_true,ray,mul_max_of_nonneg _ _ hr,mul_add]
    rw [mul_left_comm]
  · simp only [radial,h,ite_false,ray]
    ring

theorem radial_lower (P : Finset E) (a : Flag ends sides) (h : valid u) :
    u.2.1 + u.2.2 ≤ radial P a u := by
  unfold radial
  split
  · exact le_max_right _ _
  · linarith [h.2.1,h.2.2.1]

theorem radial_in (P : Finset E) (a : Flag ends sides) (h : valid u) :
    inside P a u ↔ radial P a u ≤ 1 := by
  have hu := h.2.2.2
  by_cases he : a.e ∈ P
  · simp only [inside,radial,he,ite_true,max_le_iff]
    constructor
    · intro h'
      constructor <;> linarith [h.1]
    · intro h'
      linarith [h'.1]
  · simp only [inside,radial,he,ite_false]
    constructor <;> intro h' <;> linarith

theorem radial_rim (P : Finset E) (a : Flag ends sides) (h : valid u) :
    rimAt P ∅ a u ↔ radial P a u = 1 := by
  have hu := h.2.2.2
  by_cases he : a.e ∈ P
  · simp only [rimAt,radial,he,ite_true,max_eq_iff,Finset.notMem_empty,not_false_eq_true,
      true_and]
    constructor
    · rintro (e|⟨e,k⟩)
      · left
        constructor <;> linarith [h.1]
      · right
        constructor <;> linarith
    · rintro (⟨e,k⟩|⟨e,k⟩)
      · exact Or.inl (by linarith)
      · exact Or.inr ⟨by linarith,by linarith⟩
  · simp only [rimAt,radial,he,ite_false]
    constructor <;> intro e <;> linarith

theorem ray_onto (hv : valid u) (hi : inside P a u) :
    ∃ (s t : DiskI), ray (along P ∅ a s) t.val = u := by
  let r := radial P a u
  have le : u.2.1 + u.2.2 ≤ r := radial_lower P a hv
  have nn := hv.2.1
  have nn' := hv.2.2.1
  rcases lt_or_eq_of_le ((add_nonneg nn nn').trans le) with h|h
  · let v := ray u r⁻¹
    have vv : valid v := ray_valid hv (inv_nonneg.mpr h.le) ((inv_mul_le_one₀ h).mpr le)
    have vr : rimAt P ∅ a v := (radial_rim P a vv).mpr
      ((radial_scale _ _ _ (inv_nonneg.mpr h.le)).trans (inv_mul_cancel₀ h.ne'))
    obtain ⟨s,hs⟩ := along_onto a vv vr
    refine ⟨s,⟨r,h.le,(radial_in _ _ hv).mp hi⟩,?_⟩
    rw [hs]
    change ray (ray u r⁻¹) r = u
    rw [ray_mul,mul_inv_cancel₀ h.ne',ray_one hv]
  · refine ⟨0,0,?_⟩
    change ray _ 0 = u
    simp only [ray,zero_mul,sub_zero]
    exact Prod.ext (by linarith [hv.2.2.2]) (Prod.ext (by linarith) (by linarith))

end SurfaceExact.Chart
