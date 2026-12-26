import SolverSweepLimit

namespace FiniteDrawing.FiniteZero.Sweep
open Set Filter Topology
variable {X : Type} [MetricSpace X] {K : Set X} {t : X → ℝ} {I : Set ℝ}
    {H : X × X → ℝ}

def LocalMinimum (S : Set X) (H : X × X → ℝ) (v : ℝ) : Prop :=
  ∃ z ∈ S ×ˢ S, H z = v ∧ ∀ᶠ w in 𝓝[S ×ˢ S] z, H z ≤ H w

theorem small_pair (comp : IsCompact K) (hc : Continuous H) (zero : ∀ x, H (x,x) = 0)
    {δ : ℝ} (pos : 0 < δ) :
    ∃ r : ℝ, 0 < r ∧ ∀ x ∈ K, ∀ y ∈ K, Dist.dist x y < r → H (x,y) < δ := by
  let bad := (K ×ˢ K) ∩ {z | δ ≤ H z}
  have compact : IsCompact bad :=
    (comp.prod comp).inter_right (isClosed_le continuous_const hc)
  by_cases nz : bad.Nonempty
  · obtain ⟨⟨u,v⟩,⟨_,mem⟩,min⟩ := compact.exists_isMinOn nz
      (continuous_fst.dist continuous_snd).continuousOn
    have ne : u ≠ v := by
      intro e
      subst v
      exact pos.not_ge ((show δ ≤ H (u,u) from mem).trans (zero _).le)
    refine ⟨_,dist_pos.mpr ne,fun x hx y hy d => ?_⟩
    by_contra! large
    exact d.not_ge (min (show (x,y) ∈ bad from ⟨⟨hx,hy⟩,large⟩))
  · refine ⟨1,one_pos,fun x hx y hy _ => ?_⟩
    by_contra! large
    exact nz ⟨(x,y),⟨hx,hy⟩,large⟩

theorem split_compact {x y : X} (comp : IsCompact K)
    (hx : x ∈ K) (hy : y ∈ K) (no : y ∉ connectedComponentIn K x) :
    ∃ A B : Set X, IsClosed A ∧ IsClosed B ∧ x ∈ A ∧ y ∈ B ∧
      Disjoint A B ∧ A ∪ B = K := by
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp comp
  let a : K := ⟨x,hx⟩
  let b : K := ⟨y,hy⟩
  have sep : ∃ U : Set K, IsClopen U ∧ a ∈ U ∧ b ∉ U := by
    by_contra! same
    apply no
    rw [connectedComponentIn_eq_image hx,connectedComponent_eq_iInter_isClopen]
    exact ⟨b,mem_iInter.mpr (fun U => same U.val U.property.1 U.property.2),rfl⟩
  obtain ⟨U,c,ha,hb⟩ := sep
  have closed := comp.isClosed.isClosedMap_subtypeVal
  refine ⟨_,_,closed _ c.isClosed,closed _ c.compl.isClosed,⟨a,ha,rfl⟩,⟨b,hb,rfl⟩,?_,?_⟩
  · apply disjoint_left.mpr
    rintro _ ⟨i,hi,rfl⟩ ⟨j,hj,e⟩
    exact hj (Subtype.ext e ▸ hi)
  · rw [← image_union,union_compl_self,image_univ,Subtype.range_coe]

theorem min_pair {x y : X} (comp : IsCompact K)
    (hc : Continuous H) (pos : ∀ z : X × X, z.1 ≠ z.2 → 0 < H z)
    (hx : x ∈ K) (hy : y ∈ K) (no : y ∉ connectedComponentIn K x) :
    ∃ v, 0 < v ∧ v ≤ H (x,y) ∧ LocalMinimum K H v := by
  obtain ⟨A,B,ca,cb,ha,hb,sep,cov⟩ := split_compact comp hx hy no
  have sa : A ⊆ K := cov ▸ subset_union_left
  have sb : B ⊆ K := cov ▸ subset_union_right
  have compact := (comp.of_isClosed_subset ca sa).prod (comp.of_isClosed_subset cb sb)
  obtain ⟨z,mem,min⟩ := compact.exists_isMinOn ⟨(x,y),ha,hb⟩ hc.continuousOn
  have left : z.1 ∉ B := fun h => disjoint_left.mp sep mem.1 h
  have right : z.2 ∉ A := fun h => disjoint_left.mp sep h mem.2
  refine ⟨_,pos z (fun e => right (e ▸ mem.1)),min (show (x,y) ∈ A ×ˢ B from ⟨ha,hb⟩),
    z,⟨sa mem.1,sb mem.2⟩,rfl,?_⟩
  have op := (cb.isOpen_compl.preimage (show Continuous (Prod.fst : X × X → X) from continuous_fst)).inter
    (ca.isOpen_compl.preimage continuous_snd)
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (op.mem_nhds (show z ∈ _ from ⟨left,right⟩))] with w hw near
  have wa : w.1 ∈ A ∪ B := cov.symm ▸ hw.1
  have wb : w.2 ∈ A ∪ B := cov.symm ▸ hw.2
  exact min (show w ∈ A ×ˢ B from ⟨wa.resolve_right near.1,wb.resolve_left near.2⟩)

theorem gap_of_minima (comp : IsCompact K) (cont : ContinuousOn t K)
    (hc : Continuous H) (zero : ∀ x, H (x,x) = 0) (pos : ∀ z : X × X, z.1 ≠ z.2 → 0 < H z)
    (clear : ∀ a ∈ I, ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ b in 𝓝 a,
      ∀ v, 0 < v → v < δ → ¬LocalMinimum (fiber K t b) H v) :
    Gap K t I := by
  intro a ha
  obtain ⟨δ,d,clear⟩ := clear a ha
  obtain ⟨r,h,small⟩ := small_pair comp hc zero d
  refine ⟨r,h,?_⟩
  filter_upwards [clear] with b safe
  intro x hx y hy near
  by_contra no
  obtain ⟨v,vp,le,min⟩ := min_pair (compact_fiber comp cont b) hc pos hx hy no
  exact safe v vp (le.trans_lt (small x hx.1 y hy.1 near)) min

#print axioms gap_of_minima
end FiniteDrawing.FiniteZero.Sweep
