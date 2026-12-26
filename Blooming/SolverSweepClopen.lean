import SolverSweep

namespace FiniteDrawing.FiniteZero.Sweep
open Set Filter Topology
variable {X : Type} [MetricSpace X] {K : Set X} {t : X → ℝ} {I : Set ℝ}
    {σ : ℝ → X} {a : ℝ} {x : X}

theorem fiber_near (comp : IsCompact K) (cont : ContinuousOn t K) {U : Set X}
    (op : IsOpen U) (all : fiber K t a ⊆ U) : ∀ᶠ b in 𝓝 a, fiber K t b ⊆ U := by
  have closed := ((comp.diff op).image_of_continuousOn (cont.mono sdiff_subset)).isClosed
  have mem : a ∈ (t '' (K \ U))ᶜ := by
    rintro ⟨y,⟨hy,out⟩,e⟩
    exact out (all ⟨hy,e⟩)
  filter_upwards [closed.isOpen_compl.mem_nhds mem] with b hb
  intro y hy
  by_contra out
  exact hb ⟨y,⟨hy.1,out⟩,hy.2⟩

theorem Regular.apart (h : Regular K t I) (s : Section K t I σ) (ha : a ∈ I)
    (hx : x ∈ fiber K t a) (no : x ∉ part K t σ a) :
    ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ ∀ᶠ b in 𝓝 a, Disjoint V (part K t σ b) := by
  obtain ⟨r,hr,gap⟩ := h.gap a ha
  let U := Metric.thickening (r/3) (part K t σ a)
  let V := Metric.thickening (r/3) (fiber K t a \ part K t σ a)
  have pos : 0 < r/3 := by linarith
  have op : IsOpen U := Metric.isOpen_thickening
  have op' : IsOpen V := Metric.isOpen_thickening
  have left : part K t σ a ⊆ U := Metric.self_subset_thickening pos _
  have right : fiber K t a \ part K t σ a ⊆ V := Metric.self_subset_thickening pos _
  have cov : fiber K t a ⊆ U ∪ V := by
    intro z hz
    by_cases ok : z ∈ part K t σ a
    · exact Or.inl (left ok)
    · exact Or.inr (right ⟨hz,ok⟩)
  have separate : Disjoint U V := by
    apply disjoint_left.mpr
    intro z hu hv
    obtain ⟨u,hu,du⟩ := Metric.mem_thickening_iff.mp hu
    obtain ⟨v,⟨hv,out⟩,dv⟩ := Metric.mem_thickening_iff.mp hv
    apply out
    unfold part
    rw [connectedComponentIn_eq hu]
    apply gap.self_of_nhds _ (part_sub _ _ _ _ hu) _ hv
    linarith [dist_triangle_left u v z]
  refine ⟨V,op',right ⟨hx,no⟩,?_⟩
  have anchor := left (mem_connectedComponentIn (s.mem a ha))
  have near := (s.cont.continuousAt (h.op.mem_nhds ha)).eventually (op.eventually_mem anchor)
  filter_upwards [near,h.op.mem_nhds ha,fiber_near h.comp h.cont (op.union op') cov] with b ok hb sub
  apply separate.symm.mono_right
  exact IsPreconnected.subset_left_of_subset_union op op' separate
    ((part_sub K t σ b).trans sub) ⟨_,mem_connectedComponentIn (s.mem b hb),ok⟩
    isPreconnected_connectedComponentIn

theorem Regular.clopen (h : Regular K t I) (s : Section K t I σ) :
    IsClopen {x : slab K t I | x.val ∈ sat K t I σ} := by
  have π : Continuous (fun x : slab K t I => t x.val) :=
    h.cont.comp_continuous continuous_subtypeVal (fun x => x.property.1)
  constructor
  · rw [← isOpen_compl_iff]
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    have no : x.val ∉ part K t σ (t x.val) := fun m => hx ⟨x.property.2,m⟩
    obtain ⟨V,op,mem,sep⟩ := h.apart s x.property.2 ⟨x.property.1,rfl⟩ no
    filter_upwards [(op.preimage continuous_subtypeVal).mem_nhds (show x.val ∈ V from mem),
      (π.tendsto x).eventually sep] with y vy dy
    intro sy
    exact disjoint_left.mp dy vy sy.2
  · apply isOpen_iff_mem_nhds.mpr
    intro x hx
    obtain ⟨r,pos,g⟩ := h.near s x.property.2 hx.2
    filter_upwards [(continuous_subtypeVal.tendsto x) (Metric.ball_mem_nhds _ pos),
      (π.tendsto x).eventually g] with y hy gy
    exact ⟨y.property.2,gy y.val ⟨y.property.1,rfl⟩ hy⟩

#print axioms Regular.clopen
end FiniteDrawing.FiniteZero.Sweep
