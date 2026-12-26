import SolverSweepClopen
import SolverPatches

namespace FiniteDrawing.FiniteZero.Sweep
open Set Filter Topology Metric
variable {X : Type} [MetricSpace X] {K : Set X} {t : X → ℝ} {I : Set ℝ}

def NoExtrema (K : Set X) (t : X → ℝ) (I : Set ℝ) : Prop :=
  ∀ x ∈ K, t x ∈ I →
    ¬(∀ᶠ y in 𝓝[K] x, t x ≤ t y) ∧ ¬(∀ᶠ y in 𝓝[K] x, t y ≤ t x)

def LocalPieces (K : Set X) : Prop :=
  ∀ x ∈ K, ∀ r : ℝ, 0 < r → ∃ U ∈ 𝓝[K] x, IsPreconnected U ∧ U ⊆ K ∩ ball x r

theorem LocalPieces.openFibers (pieces : LocalPieces K) (cont : ContinuousOn t K)
    (no : NoExtrema K t I) : OpenFibers K t I := by
  intro a ha x hx r pos
  obtain ⟨hx,rfl⟩ := hx
  obtain ⟨lo,hi⟩ := no x hx ha
  obtain ⟨U,near,c,sub⟩ := pieces x hx r pos
  have left : ∃ u ∈ U, t u < t x := by
    by_contra! bad
    exact lo (Filter.mem_of_superset near bad)
  have right : ∃ v ∈ U, t x < t v := by
    by_contra! bad
    exact hi (Filter.mem_of_superset near bad)
  obtain ⟨u,hu,lu⟩ := left
  obtain ⟨v,hv,lv⟩ := right
  filter_upwards [Ioo_mem_nhds lu lv] with b hb
  obtain ⟨y,hy,eq⟩ := c.intermediate_value hu hv
    (cont.mono (sub.trans inter_subset_left)) (Ioo_subset_Icc_self hb)
  exact ⟨y,⟨(sub hy).1,eq⟩,(sub hy).2⟩

theorem localPieces_of_covers (cover : ∀ x ∈ K, ∀ r : ℝ, 0 < r →
    ∃ T : Set (Set X), T.Finite ∧
      (∀ C ∈ T, C ⊆ K ∩ closedBall x r ∧ IsClosed C ∧ IsPreconnected C) ∧
      ∀ z ∈ K ∩ closedBall x r, ∃ C ∈ T, z ∈ C) : LocalPieces K := by
  intro x hx r pos
  obtain ⟨T,fin,sub,cov⟩ := cover x hx (r/2) (half_pos pos)
  let far := {C ∈ T | x ∉ C}
  have closed : IsClosed (⋃₀ far) :=
    (fin.subset (show far ⊆ T from fun _ h => h.1)).isClosed_sUnion (fun C h => (sub C h.1).2.1)
  have mem : x ∈ (⋃₀ far)ᶜ := by
    rintro ⟨C,h,hx⟩
    exact h.2 hx
  refine ⟨connectedComponentIn (K ∩ closedBall x (r/2)) x,?_,
    isPreconnected_connectedComponentIn,(connectedComponentIn_subset _ _).trans
      (inter_subset_inter_right _ (closedBall_subset_ball (half_lt_self pos)))⟩
  apply mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
  refine ⟨_,inter_mem (closed.isOpen_compl.mem_nhds mem) (closedBall_mem_nhds x (half_pos pos)),?_⟩
  rintro y ⟨⟨out,near⟩,hy⟩
  obtain ⟨C,hC,cy⟩ := cov y ⟨hy,near⟩
  have cx : x ∈ C := by
    by_contra bad
    exact out ⟨C,⟨hC,bad⟩,cy⟩
  exact (sub C hC).2.2.subset_connectedComponentIn cx (sub C hC).1 cy

variable {ι : Type} [Fintype ι] {d : ℕ} {P : (ι → ℝ) → ℝ}

theorem polynomial_local (hp : Degree d P) : LocalPieces {x | P x = 0} := by
  apply localPieces_of_covers
  intro x _ r hr
  obtain ⟨T,fin,_,sub,cov⟩ := box_cover hp x hr
  exact ⟨T,fin,fun C h => ⟨(sub C h).1,(sub C h).2.1.isClosed,(sub C h).2.2⟩,cov⟩

theorem polynomial_regular (hp : Degree d P) {u : (ι → ℝ) → ℝ}
    (comp : IsCompact {x | P x = 0}) (cont : ContinuousOn u {x | P x = 0})
    (op : IsOpen I) (no : NoExtrema {x | P x = 0} u I) (gap : Gap {x | P x = 0} u I) :
    Regular {x | P x = 0} u I :=
  ⟨comp,cont,op,(polynomial_local hp).openFibers cont no,gap⟩

#print axioms polynomial_regular
end FiniteDrawing.FiniteZero.Sweep
