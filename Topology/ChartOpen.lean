import ChartStar

noncomputable section
namespace SurfaceExact.Chart
open Set
open scoped Classical
set_option maxHeartbeats 750000

variable {V E F X : Type} {ends : E → Finset V} {sides : E → Finset F}
variable [TopologicalSpace X] {W : Set X}

variable (c : Chart ends sides W)

theorem star_subset (i : Node V E F) : c.star i ⊆ W := by
  rintro p ⟨a,_,u,hv,_,he⟩
  exact (c.cover _).mpr ⟨a,u,hv,he⟩

theorem star_connected (i : Node V E F) : IsPreconnected (c.openStar i) := by
  rw [← Topology.IsInducing.subtypeVal.isPreconnected_image,openStar]
  have h : Subtype.val '' (Subtype.val ⁻¹' c.star i : Set W) = c.star i := by
    rw [image_preimage_eq_inter_range,Subtype.range_coe,inter_eq_self_of_subset_left
      (c.star_subset i)]
  rw [h]
  rcases (c.star i).eq_empty_or_nonempty with e|⟨_,a,ha,_⟩
  · rw [e]; exact isPreconnected_empty
  apply isPreconnected_of_forall (c.point a (peak i))
  rintro p ⟨b,hb,u,hv,hp,he⟩
  refine ⟨c.point b '' {u | valid u ∧ 0 < value i u},?_,
    ⟨peak i,good_peak _,c.peak_eq hb ha⟩,⟨u,⟨hv,hp⟩,he⟩,
    (convex_positive i).isPreconnected.image _ (c.continuous b).continuousOn⟩
  rintro _ ⟨v,h,rfl⟩
  exact (c.star_iff b h.1 i).mpr ⟨hb,h.2⟩

theorem star_cover (p : W) : ∃ i, p ∈ c.openStar i := by
  obtain ⟨a,u,hu,he⟩ := (c.cover _).mp p.property
  have aux (i : Node V E F) (ha : a.has i) (hp : 0 < value i u) :
      p ∈ c.openStar i := ⟨a,ha,u,hu,hp,he⟩
  by_cases h : 0 < u.1
  · exact ⟨.inl a.x,aux _ (.inl rfl) h⟩
  by_cases k : 0 < u.2.1
  · exact ⟨.inr (.inl a.e),aux _ (.inr (.inl rfl)) k⟩
  exact ⟨.inr (.inr a.f),aux _ (.inr (.inr rfl)) (show 0 < u.2.2 by linarith [hu.2.2.2])⟩

variable [Fintype V] [Fintype E] [Fintype F] [T2Space X]

theorem star_open (i : Node V E F) : IsOpen (c.openStar i) := by
  let bad (a : Flag ends sides) := {u | valid u ∧ ¬(a.has i ∧ 0 < value i u)}
  have closed (a : Flag ends sides) : IsClosed (c.point a '' bad a) := by
    apply IsCompact.isClosed
    apply IsCompact.image _ (c.continuous a)
    change IsCompact ({u | valid u} ∩ {u | ¬(a.has i ∧ 0 < value i u)})
    apply compact_domain.inter_right
    by_cases h : a.has i
    · simp only [h,true_and,not_lt]
      exact isClosed_le (continuous_value i) continuous_const
    simp [h]
  have e : (c.openStar i)ᶜ =
      (Subtype.val : W → X) ⁻¹' (⋃ a, c.point a '' bad a) := by
    ext p
    change p.val ∉ c.star i ↔ p.val ∈ ⋃ a, c.point a '' bad a
    constructor
    · intro h
      obtain ⟨a,u,hu,he⟩ := (c.cover _).mp p.property
      exact mem_iUnion.mpr ⟨a,u,⟨hu,fun k => h (he ▸ (c.star_iff a hu i).mpr k)⟩,he⟩
    intro h hp
    obtain ⟨a,u,⟨hu,hb⟩,he⟩ := mem_iUnion.mp h
    exact hb ((c.star_iff a hu i).mp (he.symm ▸ hp))
  rw [← isClosed_compl_iff,e]
  exact (isClosed_iUnion_of_finite closed).preimage continuous_subtypeVal

end SurfaceExact.Chart
