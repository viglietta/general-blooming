import SolverSweepOpen

namespace FiniteDrawing.FiniteZero.Sweep
open Set Filter Topology
variable {X : Type} [MetricSpace X] {K : Set X} {t : X → ℝ} {I : Set ℝ}
    {σ : ℝ → X} {a : ℝ} {x : X}

theorem Regular.component (h : Regular K t I) (c : IsConnected I)
    (s : Section K t I σ) (hx : x ∈ sat K t I σ) :
    connectedComponentIn (slab K t I) x = sat K t I σ := by
  refine Subset.antisymm ?_ ((s.connected c).isPreconnected.subset_connectedComponentIn
    hx (sat_sub _ _ _ _))
  rw [connectedComponentIn_eq_image (sat_sub _ _ _ _ hx)]
  rintro _ ⟨y,hy,rfl⟩
  exact (h.clopen s).connectedComponent_subset hx hy

theorem Regular.image_open (h : Regular K t I) {U : Set (slab K t I)} (op : IsOpen U) :
    IsOpen ((fun x : slab K t I => t x.val) '' U) := by
  obtain ⟨V,vop,rfl⟩ := isOpen_induced_iff.mp op
  apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨r,pos,small⟩ := Metric.isOpen_iff.mp vop x.val hx
  filter_upwards [h.op.mem_nhds x.property.2,
    h.localOpen (t x.val) x.property.2 x.val ⟨x.property.1,rfl⟩ r pos] with b hb close
  obtain ⟨y,hy,d⟩ := close
  exact ⟨⟨y,hy.1,hy.2.symm ▸ hb⟩,small d,hy.2⟩

theorem Regular.all_of_level (h : Regular K t I) (c : IsPreconnected I)
    {U : Set (slab K t I)} (cl : IsClopen U)
    (ha : a ∈ I) (hit : ∀ x : slab K t I, t x.val = a → x ∈ U) :
    ∀ x, x ∈ U := by
  let p := fun x : slab K t I => t x.val
  have op : IsOpen (p '' Uᶜ) := h.image_open cl.isClosed.isOpen_compl
  obtain ⟨V,cv,e⟩ := isClosed_induced_iff.mp cl.compl.isClosed
  let A := t '' (K ∩ V)
  have closed : IsClosed A :=
    ((h.comp.inter_right cv).image_of_continuousOn (h.cont.mono inter_subset_left)).isClosed
  have sub : p '' Uᶜ ⊆ A := by
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨x.val,⟨x.property.1,show x ∈ Subtype.val ⁻¹' V by rwa [e]⟩,rfl⟩
  have full : I ⊆ Aᶜ ∪ (p '' Uᶜ) := by
    intro b hb
    by_cases ok : b ∈ A
    · obtain ⟨x,⟨hx,hv⟩,rfl⟩ := ok
      exact Or.inr ⟨⟨x,hx,hb⟩,by rw [← e]; exact hv,rfl⟩
    · exact Or.inl ok
  have miss : a ∈ Aᶜ := by
    rintro ⟨x,⟨hx,hv⟩,rfl⟩
    have out : (⟨x,hx,ha⟩ : slab K t I) ∈ Uᶜ := by rw [← e]; exact hv
    exact out (hit _ rfl)
  have avoid := c.subset_left_of_subset_union closed.isOpen_compl op
    (disjoint_compl_left.mono_right sub) full ⟨_,ha,miss⟩
  intro x
  by_contra no
  exact avoid x.property.2 (sub ⟨x,no,rfl⟩)

variable {J : Type} [Finite J] {f : J → ℝ → X}

theorem Regular.finite_sections (h : Regular K t I) (c : IsPreconnected I)
    (sec : ∀ j, Section K t I (f j)) (ha : a ∈ I)
    (sample : ∀ x ∈ fiber K t a, ∃ j, x ∈ part K t (f j) a) :
    ∀ x ∈ slab K t I, ∃ j, x ∈ sat K t I (f j) := by
  let S := fun j => {x : slab K t I | x.val ∈ sat K t I (f j)}
  have cl : IsClopen (⋃ j, S j) := isClopen_iUnion_of_finite (fun j => h.clopen (sec j))
  have hit (x : slab K t I) (eq : t x.val = a) : x ∈ ⋃ j, S j := by
    obtain ⟨j,hj⟩ := sample x.val ⟨x.property.1,eq⟩
    exact mem_iUnion.mpr ⟨j,part_sat ha hj⟩
  intro x hx
  obtain ⟨j,hj⟩ := mem_iUnion.mp (h.all_of_level c cl ha hit ⟨x,hx⟩)
  exact ⟨j,hj⟩

theorem Regular.component_iff (h : Regular K t I) (c : IsPreconnected I)
    (sec : ∀ j, Section K t I (f j)) (ha : a ∈ I)
    (sample : ∀ x ∈ fiber K t a, ∃ j, x ∈ part K t (f j) a)
    (hx : x ∈ slab K t I) (y : X) :
    y ∈ connectedComponentIn (slab K t I) x ↔
      ∃ j, x ∈ sat K t I (f j) ∧ y ∈ sat K t I (f j) := by
  have conn : IsConnected I := ⟨⟨_,ha⟩,c⟩
  constructor
  · intro hy
    obtain ⟨j,hj⟩ := h.finite_sections c sec ha sample x hx
    exact ⟨j,hj,(h.component conn (sec j) hj) ▸ hy⟩
  · rintro ⟨j,hj,hy⟩
    rwa [h.component conn (sec j) hj]

#print axioms Regular.all_of_level
#print axioms Regular.finite_sections
#print axioms Regular.component_iff
end FiniteDrawing.FiniteZero.Sweep
