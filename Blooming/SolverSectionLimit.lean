import SolverExtremumFamily
import SolverSweepTrack

namespace FiniteDrawing.FiniteZero.Sweep
open Filter Topology Set Thom Bridge.Workspace.Extremum
noncomputable section

variable {n : ℕ} {a b d : ℝ} {I : Set ℝ} {γ : ℝ → Fin n → ℝ} {K : Set (Fin n → ℝ)}

def Algebraic (I : Set ℝ) (γ : ℝ → Fin n → ℝ) : Prop :=
  ∀ i, ∃ N D : ℕ, ∃ g : ℕ → ℕ → ℝ, (∃ j ≤ N, ∃ k ≤ D, g j k ≠ 0) ∧
    ∀ t ∈ I, twoValue N D g t (γ t i) = 0

def FiniteLevels (I : Set ℝ) (γ : ℝ → Fin n → ℝ) : Prop :=
  ∀ i, ∀ x y : ℝ, x < y → ∃ v ∈ Ioo x y, {t ∈ I | γ t i = v}.Finite

theorem transpose_value (N D : ℕ) (g : ℕ → ℕ → ℝ) (t v : ℝ) :
    twoValue N D g t v = value D (fun k => value N (fun j => g j k) v) t := by
  simp only [twoValue,value,Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
  ring

theorem Algebraic.finite_levels (alg : Algebraic I γ) : FiniteLevels I γ := by
  intro i x y lt
  obtain ⟨N,D,g,⟨j,hj,k,hk,ne⟩,law⟩ := alg i
  let q (l : ℕ) (v : ℝ) := value N (fun r => g r l) v
  have fin : {v | q k v = 0}.Finite :=
    (root_count (d:=N) (f:=fun r => g r k) ⟨j,hj,ne⟩).1
  have good : ∃ v ∈ Ioo x y, q k v ≠ 0 := by
    by_contra! bad
    exact Set.Ioo_infinite lt (fin.subset bad)
  obtain ⟨v,hv,live⟩ := good
  have roots := (root_count (d:=D) (f:=fun l => q l v) ⟨k,hk,live⟩).1
  refine ⟨v,hv,roots.subset ?_⟩
  rintro t ⟨ht,rfl⟩
  exact (transpose_value _ _ _ _ _).symm.trans (law t ht)

theorem FiniteLevels.cluster_le (fin : FiniteLevels (Ioo a b) γ)
    (cont : ContinuousOn γ (Ioo a b)) (outside : d ∉ Ioo a b)
    {x y : Fin n → ℝ} (hx : MapClusterPt x (𝓝[Ioo a b] d) γ)
    (hy : MapClusterPt y (𝓝[Ioo a b] d) γ) (i : Fin n) : y i ≤ x i := by
  by_contra! lt
  obtain ⟨v,⟨lo,hi⟩,finite⟩ := fin i _ _ lt
  have safe : {t ∈ Ioo a b | γ t i = v}ᶜ ∈ 𝓝 d :=
    finite.isClosed.isOpen_compl.mem_nhds (fun h => outside h.1)
  obtain ⟨l,r,hd,away⟩ := mem_nhds_iff_exists_Ioo_subset.mp safe
  let U := Ioo a b ∩ Ioo l r
  have near : ∀ᶠ t in 𝓝[Ioo a b] d, t ∈ U :=
    inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (isOpen_Ioo.mem_nhds hd))
  have low : ∃ᶠ t in 𝓝[Ioo a b] d, γ t i < v := hx.frequently
    ((continuous_apply i).continuousAt.eventually (gt_mem_nhds lo))
  have high : ∃ᶠ t in 𝓝[Ioo a b] d, v < γ t i := hy.frequently
    ((continuous_apply i).continuousAt.eventually (lt_mem_nhds hi))
  obtain ⟨s,hs,su⟩ := (low.and_eventually near).exists
  obtain ⟨t,ht,tu⟩ := (high.and_eventually near).exists
  have conn : IsPreconnected U := by rw [show U = _ from Ioo_inter_Ioo]; exact isPreconnected_Ioo
  have c : ContinuousOn (fun w => γ w i) U :=
    (continuous_apply i).comp_continuousOn (cont.mono inter_subset_left)
  obtain ⟨w,hw,e⟩ := conn.intermediate_value su tu c (show v ∈ Icc (γ s i) (γ t i) from ⟨hs.le,ht.le⟩)
  exact away hw.2 ⟨hw.1,e⟩

def prolong (a b : ℝ) (γ : ℝ → Fin n → ℝ) (d : ℝ) := limUnder (𝓝[Ioo a b] d) γ

theorem prolong_eq (cont : ContinuousOn γ (Ioo a b)) :
    EqOn (prolong a b γ) γ (Ioo a b) := by
  intro t ht
  have : (𝓝[Ioo a b] t).NeBot := mem_closure_iff_nhdsWithin_neBot.mp (subset_closure ht)
  exact (cont t ht).tendsto.limUnder_eq

theorem FiniteLevels.limit (fin : FiniteLevels (Ioo a b) γ)
    (cont : ContinuousOn γ (Ioo a b)) (comp : IsCompact K) (mem : MapsTo γ (Ioo a b) K)
    (ab : a < b) (hd : d ∈ Icc a b) :
    prolong a b γ d ∈ K ∧ Tendsto γ (𝓝[Ioo a b] d) (𝓝 (prolong a b γ d)) := by
  have : (𝓝[Ioo a b] d).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp ((closure_Ioo ab.ne).symm ▸ hd)
  by_cases inside : d ∈ Ioo a b
  · rw [prolong_eq cont inside]
    exact ⟨mem inside,(cont d inside).tendsto⟩
  have near : ∀ᶠ t in 𝓝[Ioo a b] d, γ t ∈ K :=
    Filter.mem_of_superset self_mem_nhdsWithin mem
  obtain ⟨x,hx,cx⟩ := comp.exists_mapClusterPt_of_frequently near.frequently
  have lim : Tendsto γ (𝓝[Ioo a b] d) (𝓝 x) := by
    apply comp.tendsto_nhds_of_unique_mapClusterPt near
    intro y _ cy
    exact funext fun i => le_antisymm (fin.cluster_le cont inside cx cy i)
      (fin.cluster_le cont inside cy cx i)
  rw [show prolong a b γ d = x from lim.limUnder_eq]
  exact ⟨hx,lim⟩

theorem Algebraic.unique_limit (alg : Algebraic (Ioo a b) γ)
    (cont : ContinuousOn γ (Ioo a b)) (comp : IsCompact K) (mem : MapsTo γ (Ioo a b) K)
    (ab : a < b) (hd : d ∈ Icc a b) :
    ∃! x, x ∈ K ∧ Tendsto γ (𝓝[Ioo a b] d) (𝓝 x) := by
  have : (𝓝[Ioo a b] d).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp ((closure_Ioo ab.ne).symm ▸ hd)
  have lim := alg.finite_levels.limit cont comp mem ab hd
  exact ⟨_,lim,fun _ h => tendsto_nhds_unique h.2 lim.2⟩

theorem FiniteLevels.extend (fin : FiniteLevels (Ioo a b) γ)
    (cont : ContinuousOn γ (Ioo a b)) (comp : IsCompact K) (mem : MapsTo γ (Ioo a b) K)
    (ab : a < b) :
    ContinuousOn (prolong a b γ) (Icc a b) ∧ MapsTo (prolong a b γ) (Icc a b) K := by
  refine ⟨?_,fun _ h => (fin.limit cont comp mem ab h).1⟩
  intro t ht
  have lim := (fin.limit cont comp mem ab ht).2
  have eq : γ =ᶠ[𝓝[Ioo a b] t] prolong a b γ :=
    Filter.mem_of_superset self_mem_nhdsWithin (fun _ h => (prolong_eq cont h).symm)
  have low : ContinuousWithinAt (prolong a b γ) (Ioo a b) t := lim.congr' eq
  apply (low.insert' (y:=b) |>.insert' (y:=a)).mono
  intro z hz
  rcases hz.1.eq_or_lt with e|l
  · exact .inl e.symm
  rcases hz.2.eq_or_lt with e|r
  · exact .inr (.inl e)
  · exact .inr (.inr ⟨l,r⟩)

theorem Algebraic.extension (alg : Algebraic (Ioo a b) γ)
    (cont : ContinuousOn γ (Ioo a b)) (comp : IsCompact K) (mem : MapsTo γ (Ioo a b) K)
    (ab : a < b) :
    ∃ f, ContinuousOn f (Icc a b) ∧ MapsTo f (Icc a b) K ∧ EqOn f γ (Ioo a b) := by
  obtain ⟨c,h⟩ := alg.finite_levels.extend cont comp mem ab
  exact ⟨_,c,h,prolong_eq cont⟩

variable {u : (Fin n → ℝ) → ℝ}

theorem Section.extend (s : Section K u (Ioo a b) γ) (alg : Algebraic (Ioo a b) γ)
    (comp : IsCompact K) (cont : ContinuousOn u K) (ab : a < b) :
    Section K u (Icc a b) (prolong a b γ) := by
  have mem : MapsTo γ (Ioo a b) K := fun t ht => (s.mem t ht).1
  refine ⟨(alg.finite_levels.extend s.cont comp mem ab).1,?_⟩
  intro t ht
  exact (s.endpoint comp cont ((closure_Ioo ab.ne).symm ▸ ht)
    (alg.finite_levels.limit s.cont comp mem ab ht).2).2

def Section.track (s : Section K u (Ioo a b) γ) (alg : Algebraic (Ioo a b) γ)
    (comp : IsCompact K) (cont : ContinuousOn u K) (ab : a < b) (reg : Regular K u (Ioo a b)) :
    Track K u :=
  ⟨a,b,ab.le,prolong a b γ,s.extend alg comp cont ab,fun _ => reg⟩

theorem Section.track_levels (s : Section K u (Ioo a b) γ) (alg : Algebraic (Ioo a b) γ)
    (comp : IsCompact K) (cont : ContinuousOn u K) (ab : a < b) (reg : Regular K u (Ioo a b)) :
    (s.track alg comp cont ab reg).levels = Ioo a b :=
  ite_eq_left ab

theorem Section.track_eq (s : Section K u (Ioo a b) γ) (alg : Algebraic (Ioo a b) γ)
    (comp : IsCompact K) (cont : ContinuousOn u K) (ab : a < b) (reg : Regular K u (Ioo a b)) :
    EqOn (s.track alg comp cont ab reg).σ γ (Ioo a b) :=
  prolong_eq s.cont

#print axioms Algebraic.unique_limit
#print axioms Algebraic.extension
#print axioms Section.track
#print axioms FiniteLevels.limit
#print axioms Algebraic.finite_levels
end
end FiniteDrawing.FiniteZero.Sweep
