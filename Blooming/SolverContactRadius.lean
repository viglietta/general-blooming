import SolverValueGap

namespace FiniteDrawing.FiniteZero.ContactRadius
open Set Filter Topology
noncomputable section

variable {X : Type} [MetricSpace X] {K : Set X} {h f : X → ℝ} {r t : ℝ}

def cut (K : Set X) (h : X → ℝ) (t : ℝ) := K ∩ {x | h x ≤ t}

structure Tail (K : Set X) (h : X → ℝ) (r : ℝ) : Prop where
  seed : (cut K h r).Nonempty
  compact : ∀ t, r ≤ t → IsCompact (cut K h t)
  continuous : Continuous h
  lower : ∀ x ∈ K, r ≤ h x → ∀ U : Set X, IsOpen U → x ∈ U →
    ∃ y ∈ K, y ∈ U ∧ h y < h x

theorem lower_of_no_min
    (noMin : ∀ x ∈ K, r ≤ h x → ¬ (∀ᶠ y in 𝓝[K] x, h x ≤ h y)) :
    ∀ x ∈ K, r ≤ h x → ∀ U : Set X, IsOpen U → x ∈ U →
      ∃ y ∈ K, y ∈ U ∧ h y < h x := by
  intro x hx le U op mem
  by_contra miss
  apply noMin x hx le
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (op.mem_nhds mem)]
    with y hy hyU
  exact le_of_not_gt fun lt => miss ⟨y,hy,hyU,lt⟩

def cost (K : Set X) (h f : X → ℝ) (t : ℝ) := sInf (f '' cut K h t)

namespace Tail

theorem nonempty (H : Tail K h r) (ht : r ≤ t) : (cut K h t).Nonempty := by
  obtain ⟨x,hx,hb⟩ := H.seed
  exact ⟨x,hx,le_trans hb ht⟩

theorem attained (H : Tail K h r) (cf : Continuous f) (ht : r ≤ t) :
    ∃ x ∈ cut K h t, f x = cost K h f t ∧ ∀ y ∈ cut K h t, f x ≤ f y := by
  obtain ⟨x,hx,l⟩ := (H.compact t ht).exists_isMinOn (H.nonempty ht) cf.continuousOn
  have least : IsLeast (f '' cut K h t) (f x) := by
    refine ⟨⟨x,hx,rfl⟩,?_⟩
    rintro _ ⟨y,hy,rfl⟩
    exact l hy
  exact ⟨x,hx,least.csInf_eq.symm,fun _ hy => l hy⟩

theorem le_cost_at (H : Tail K h r) (cf : Continuous f) (ht : r ≤ t)
    {x : X} (hx : x ∈ cut K h t) : cost K h f t ≤ f x := by
  obtain ⟨y,_,e,least⟩ := H.attained cf ht
  exact e.symm.trans_le (least x hx)

theorem open_below (H : Tail K h r) (cf : Continuous f) (ht : r ≤ t)
    {u : ℝ} (lt : cost K h f t < u) : ∃ y ∈ K, h y < t ∧ f y < u := by
  obtain ⟨x,⟨hx,b⟩,e,_⟩ := H.attained cf ht
  have fx := e.trans_lt lt
  rcases lt_or_eq_of_le (show h x ≤ t from b) with l|l
  · exact ⟨x,hx,l,fx⟩
  obtain ⟨y,hy,fy,below⟩ := H.lower x hx (ht.trans l.ge)
    {z | f z < u} (isOpen_lt cf continuous_const) fx
  exact ⟨y,hy,below.trans_eq l,fy⟩

theorem cost_continuous (H : Tail K h r) (cf : Continuous f) :
    ContinuousOn (cost K h f) (Ici r) := by
  intro t ht
  change r ≤ t at ht
  apply tendsto_order.mpr
  constructor
  · intro u lower
    let L := cut K h (t+1) ∩ {x | f x ≤ u}
    have lt : t < t+1 := lt_add_one _
    have compact : IsCompact L :=
      (H.compact _ (ht.trans lt.le)).inter_right (isClosed_le cf continuous_const)
    have bound : ∃ a : ℝ, t < a ∧ ∀ x ∈ L, a ≤ h x := by
      by_cases ne : L.Nonempty
      · obtain ⟨x,hx,least⟩ := compact.exists_isMinOn ne H.continuous.continuousOn
        refine ⟨h x,lt_of_not_ge ?_,fun _ hy => least hy⟩
        intro le
        exact lower.not_ge ((H.le_cost_at cf ht (x:=x) ⟨hx.1.1,le⟩).trans hx.2)
      · exact ⟨_,lt,fun x hx => False.elim (ne ⟨x,hx⟩)⟩
    obtain ⟨a,gt,low⟩ := bound
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds gt),
      mem_nhdsWithin_of_mem_nhds (gt_mem_nhds lt)] with s hs sa st
    obtain ⟨x,hx,e,_⟩ := H.attained cf (show r ≤ s from hs)
    rw [← e]
    apply lt_of_not_ge
    intro fx
    have mem : x ∈ L := ⟨⟨hx.1,le_trans hx.2 (le_of_lt st)⟩,fx⟩
    exact (show s < a from sa).not_ge ((low x mem).trans hx.2)
  · intro u upper
    obtain ⟨x,hx,lt,fx⟩ := H.open_below cf ht upper
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (lt_mem_nhds lt)]
      with s hs gt
    exact (H.le_cost_at cf (show r ≤ s from hs) (x:=x) ⟨hx,le_of_lt gt⟩).trans_lt fx

theorem product {Y : Type} [MetricSpace Y] {A : Set Y} (H : Tail K h r)
    (ca : IsCompact A) (ha : A.Nonempty) :
    Tail (A ×ˢ K) (fun p => h p.2) r := by
  obtain ⟨x,hx⟩ := ha
  obtain ⟨y,hy,le⟩ := H.seed
  refine ⟨⟨(x,y),⟨hx,hy⟩,le⟩,?_,H.continuous.comp continuous_snd,?_⟩
  · intro t ht
    have eq : cut (A ×ˢ K) (fun p => h p.2) t = A ×ˢ (cut K h t) := by
      ext p
      exact and_assoc
    rw [eq]
    exact ca.prod (H.compact _ ht)
  · rintro ⟨a,b⟩ ⟨ha,hb⟩ high U op mem
    obtain ⟨z,hz,hU,lt⟩ := H.lower b hb high ((fun v => (a,v)) ⁻¹' U)
      (op.preimage (continuous_const.prodMk continuous_id)) mem
    exact ⟨(a,z),⟨ha,hz⟩,hU,lt⟩

end Tail
#print axioms Tail.cost_continuous
#print axioms Tail.product
end
end FiniteDrawing.FiniteZero.ContactRadius
