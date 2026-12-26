import SolverDegree
import Mathlib.Topology.Separation.Regular
import Mathlib.Topology.Order.Compact

namespace FiniteDrawing.FiniteZero
open Set Filter Topology

section Separation
variable {X A : Type} [TopologicalSpace X] [T2Space X] {K : Set X}

theorem open_cut (comp : IsCompact K) (a b : K)
    (ne : b ∉ connectedComponent a) :
    ∃ U V : Set X, IsOpen U ∧ IsOpen V ∧ Disjoint U V ∧ K ⊆ U ∪ V ∧
      a.val ∈ U ∧ b.val ∈ V := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp comp
  rw [connectedComponent_eq_iInter_isClopen,mem_iInter,not_forall] at ne
  obtain ⟨⟨C,hC,ha⟩,hb⟩ := ne
  let f : K → X := Subtype.val
  have left := hC.isClosed.isCompact.image (f:=f) continuous_subtypeVal
  have right := hC.compl.isClosed.isCompact.image (f:=f) continuous_subtypeVal
  have dis : Disjoint (f '' C) (f '' Cᶜ) := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,e⟩
    have eq : y = x := Subtype.ext e
    subst y
    exact hy hx
  obtain ⟨U,V,hu,hv,cu,cv,d⟩ :=
    SeparatedNhds.of_isCompact_isCompact left right dis
  refine ⟨U,V,hu,hv,d,?_,cu ⟨a,ha,rfl⟩,cv ⟨b,hb,rfl⟩⟩
  intro x hx
  by_cases h : (⟨x,hx⟩ : K) ∈ C
  · exact .inl (cu ⟨_,h,rfl⟩)
  · exact .inr (cv ⟨⟨x,hx⟩,h,rfl⟩)

theorem separate_regions [WeaklyLocallyCompactSpace X] [Finite A]
    (comp : IsCompact K) (x : A → K)
    (sep : ∀ i j, i ≠ j → x j ∉ connectedComponent (x i)) :
    ∃ U : A → Set X, (∀ i, IsOpen (U i)) ∧ (∀ i, IsCompact (closure (U i))) ∧
      (∀ i, (x i).val ∈ U i) ∧ (∀ i j, i ≠ j → Disjoint (U i) (U j)) ∧
      ∀ i, closure (U i) ∩ K ⊆ U i := by
  obtain ⟨W,hw,kw,cw⟩ := exists_isOpen_superset_and_isCompact_closure comp
  have cuts : ∀ i j, ∃ L R : Set X, IsOpen L ∧ IsOpen R ∧ Disjoint L R ∧
      K ⊆ L ∪ R ∧ (x i).val ∈ L ∧ (i ≠ j → (x j).val ∈ R) := by
    intro i j
    by_cases h : i = j
    · exact ⟨univ,∅,isOpen_univ,isOpen_empty,by simp,
        fun _ _ => .inl trivial,trivial,fun ne => (ne h).elim⟩
    obtain ⟨L,R,l,r,d,t,a,b⟩ := open_cut comp _ _ (sep i j h)
    exact ⟨L,R,l,r,d,t,a,fun _ => b⟩
  choose L R ol orr dis cov xl xr using cuts
  let U (i : A) := W ∩ ((⋂ j, L i j) ∩ ⋂ j : {j // j ≠ i}, R j.val i)
  have l (i j : A) : U i ⊆ L i j :=
    fun _ h => mem_iInter.mp h.2.1 j
  have r {i j : A} (ne : i ≠ j) : U j ⊆ R i j :=
    fun _ h => mem_iInter.mp h.2.2 ⟨i,ne⟩
  refine ⟨U,?_,?_,?_,?_,?_⟩
  · intro i
    exact hw.inter ((isOpen_iInter_of_finite (ol i)).inter
      (isOpen_iInter_of_finite fun j => orr j.val i))
  · intro i
    exact cw.of_isClosed_subset isClosed_closure (closure_mono inter_subset_left)
  · intro i
    exact ⟨kw (x i).property,mem_iInter.mpr (xl i),
      mem_iInter.mpr fun j => xr j.val i j.property⟩
  · intro i j ne
    exact (dis i j).mono (l i j) (r ne)
  · rintro i y ⟨hy,hk⟩
    refine ⟨kw hk,mem_iInter.mpr (fun j => ?_),mem_iInter.mpr (fun j => ?_)⟩
    · exact (cov i j hk).resolve_right
        (Set.disjoint_left.mp ((dis i j).closure_left (orr i j)) (closure_mono (l i j) hy))
    · exact (cov j.val i hk).resolve_left
        (Set.disjoint_left.mp ((dis j.val i).symm.closure_left (ol j.val i))
          (closure_mono (r j.property) hy))
end Separation

section Perturbation
variable {X A : Type} [TopologicalSpace X] {F : X → ℝ} {H : ℝ × X → ℝ}

theorem frontier_gap (ch : Continuous H) (initial : ∀ y, H (0,y) = F y)
    (pos : ∀ y, 0 ≤ F y) {x : X} (zero : F x = 0) {U : Set X}
    (op : IsOpen U) (compact : IsCompact (closure U))
    (safe : closure U ∩ {z | F z = 0} ⊆ U) :
    ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ z ∈ closure U \ U, H (ε,x) < H (ε,z) := by
  apply (compact.diff op).eventually_forall_of_forall_eventually
  intro z hz
  have gt : 0 < F z := lt_of_le_of_ne (pos z) (fun e => hz.2 (safe ⟨hz.1,e.symm⟩))
  have left : Continuous (fun w : ℝ × X => H (w.1,x)) :=
    ch.comp (continuous_fst.prodMk continuous_const)
  apply (isOpen_lt left ch).mem_nhds
  change H (0,x) < H (0,z)
  rw [initial,initial,zero]
  exact gt

theorem minima_eventually [T2Space X] [WeaklyLocallyCompactSpace X] [Finite A]
    (ch : Continuous H) (initial : ∀ y, H (0,y) = F y)
    (pos : ∀ y, 0 ≤ F y) (comp : IsCompact {z | F z = 0})
    (x : A → {z | F z = 0}) (sep : ∀ i j, i ≠ j → x j ∉ connectedComponent (x i)) :
    ∀ᶠ ε in 𝓝 (0 : ℝ), ∃ y : A → X, Function.Injective y ∧
      ∀ i, ∀ᶠ z in 𝓝 (y i), H (ε,y i) ≤ H (ε,z) := by
  obtain ⟨U,op,compact,inside,dis,safe⟩ := separate_regions comp x sep
  have all : ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ i, ∀ z ∈ closure (U i) \ U i, H (ε,(x i).val) < H (ε,z) :=
    Filter.eventually_all.mpr fun i =>
      frontier_gap ch initial pos (x i).property (op i) (compact i) (safe i)
  apply all.mono
  intro ε h
  have cont : Continuous (fun z => H (ε,z)) := ch.comp (continuous_const.prodMk continuous_id)
  have each (i : A) : ∃ y ∈ U i, IsLocalMin (fun z => H (ε,z)) y :=
    (compact i).exists_isLocalMin_mem_open subset_closure cont.continuousOn
      (subset_closure (inside i)) (h i) (op i)
  choose y mem least using each
  refine ⟨y,?_,least⟩
  intro i j eq
  by_contra ne
  exact Set.disjoint_left.mp (dis i j ne) (mem i) (eq.symm ▸ mem j)
end Perturbation

theorem minima {ι A : Type} [Fintype ι] [Fintype A] {F B : (ι → ℝ) → ℝ}
    (cf : Continuous F) (cb : Continuous B) (pos : ∀ x, 0 ≤ F x)
    (comp : IsCompact {x | F x = 0}) (x : A → {x | F x = 0})
    (sep : ∀ i j, i ≠ j → x j ∉ connectedComponent (x i)) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ y : A → ι → ℝ, Function.Injective y ∧
      ∀ i, ∀ᶠ z in 𝓝 (y i), F (y i) + ε * B (y i) ≤ F z + ε * B z := by
  have ch : Continuous (fun w : ℝ × (ι → ℝ) => F w.2 + w.1 * B w.2) :=
    (cf.comp continuous_snd).add (continuous_fst.mul (cb.comp continuous_snd))
  have h := minima_eventually ch (F:=F) (fun _ => by simp) pos comp x sep
  have e : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε := eventually_mem_nhdsWithin
  exact (e.and (h.filter_mono nhdsWithin_le_nhds)).exists

#print axioms minima_eventually
#print axioms minima

#print axioms open_cut
#print axioms separate_regions
end FiniteDrawing.FiniteZero
