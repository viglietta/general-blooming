import SolverContactRadius
import Mathlib.Topology.MetricSpace.HausdorffDistance

namespace FiniteDrawing.FiniteZero.ContactRadius
open Set Filter Topology
noncomputable section

variable {X Y Z : Type} [MetricSpace X] [MetricSpace Y] [MetricSpace Z]
    {A : Set X} {B : Set Y} {h : X → ℝ} {k : Y → ℝ}
    {a : X → Z} {b : Y → Z} {r s t u : ℝ}

def score (a : X → Z) (b : Y → Z) (p : X × Y) := Dist.dist (a p.1) (b p.2) ^ 2
def residual (a : X → Z) (b : Y → Z) (B : Set Y) (x : X) :=
  Metric.infDist (a x) (b '' B) ^ 2
def bounded (A : Set X) (B : Set Y) (h : X → ℝ) (k : Y → ℝ)
    (a : X → Z) (b : Y → Z) (t : ℝ) :=
  cost (cut A h t ×ˢ B) (fun p => k p.2) (score a b)
def limitCost (A : Set X) (B : Set Y) (h : X → ℝ) (a : X → Z) (b : Y → Z) :=
  cost A h (residual a b B)

theorem score_continuous (ca : Continuous a) (cb : Continuous b) :
    Continuous (score a b) :=
  ((ca.comp continuous_fst).dist (cb.comp continuous_snd)).pow 2

omit [MetricSpace Y] in
theorem residual_continuous (ca : Continuous a) (b : Y → Z) (B : Set Y) :
    Continuous (residual a b B) :=
  ((Metric.continuous_infDist_pt (b '' B)).comp ca).pow 2

omit [MetricSpace X] [MetricSpace Y] in
theorem residual_le {x : X} {y : Y} (hy : y ∈ B) :
    residual a b B x ≤ score a b (x,y) :=
  (sq_le_sq₀ Metric.infDist_nonneg dist_nonneg).mpr
    (Metric.infDist_le_dist_of_mem (mem_image_of_mem b hy))

omit [MetricSpace X] [MetricSpace Y] in
theorem residual_lt {x : X} {d : ℝ} (ne : B.Nonempty) (lt : residual a b B x < d) :
    ∃ y ∈ B, score a b (x,y) < d := by
  let v := Metric.infDist (a x) (b '' B)
  have near : {z : ℝ | z^2 < d} ∈ 𝓝 v :=
    (isOpen_lt (continuous_id.pow 2) continuous_const).mem_nhds lt
  obtain ⟨l,w,mem,sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp near
  obtain ⟨z,vz,zw⟩ := exists_between mem.2
  have zv : 0 ≤ z := le_trans (show 0 ≤ v from Metric.infDist_nonneg) vz.le
  obtain ⟨_,⟨y,hy,rfl⟩,ly⟩ :=
    (Metric.infDist_lt_iff (x:=a x) (r:=z) (ne.image b)).mp vz
  exact ⟨y,hy,lt_trans ((sq_lt_sq₀ dist_nonneg zv).mpr ly)
    (sub (show z ∈ Ioo l w from ⟨mem.1.trans vz,zw⟩))⟩

theorem Tail.base_nonempty (H : Tail A h r) : A.Nonempty := by
  obtain ⟨x,hx,_⟩ := H.seed
  exact ⟨x,hx⟩

omit [MetricSpace Y] in
theorem limit_nonneg (H : Tail A h r) (ca : Continuous a) (ht : r ≤ t) :
    0 ≤ limitCost A B h a b t := by
  obtain ⟨x,_,e,_⟩ := H.attained (residual_continuous ca b B) ht
  exact le_trans (sq_nonneg _) e.le

omit [MetricSpace Y] in
theorem limit_zero_iff (H : Tail A h r) (ne : B.Nonempty) (ca : Continuous a) (ht : r ≤ t) :
    limitCost A B h a b t = 0 ↔ ∃ x ∈ cut A h t, a x ∈ closure (b '' B) := by
  have c := residual_continuous ca b B
  constructor
  · intro z
    obtain ⟨x,hx,e,_⟩ := H.attained c ht
    exact ⟨x,hx,(Metric.mem_closure_iff_infDist_zero (ne.image b)).mpr
      (sq_eq_zero_iff.mp (e.trans z))⟩
  · rintro ⟨x,hx,hc⟩
    apply le_antisymm _ (limit_nonneg H ca ht)
    apply le_trans (H.le_cost_at c ht hx)
    rw [residual,Metric.infDist_zero_of_mem_closure hc]
    simp

theorem limit_le (H : Tail A h r) (J : Tail B k s)
    (ca : Continuous a) (cb : Continuous b) (ht : r ≤ t) (hu : s ≤ u) :
    limitCost A B h a b t ≤ bounded A B h k a b t u := by
  have T := J.product (H.compact t ht) (H.nonempty ht)
  obtain ⟨⟨x,y⟩,⟨⟨hx,hy⟩,_⟩,eq,_⟩ := T.attained (score_continuous ca cb) hu
  exact (H.le_cost_at (residual_continuous ca b B) ht hx).trans
    ((residual_le (x:=x) (a:=a) (b:=b) hy).trans_eq eq)

theorem bounded_tendsto (H : Tail A h r) (J : Tail B k s)
    (ca : Continuous a) (cb : Continuous b) (ht : r ≤ t) :
    Tendsto (bounded A B h k a b t) atTop (𝓝 (limitCost A B h a b t)) := by
  have T := J.product (H.compact t ht) (H.nonempty ht)
  apply tendsto_order.mpr
  constructor
  · intro d hd
    filter_upwards [eventually_ge_atTop s] with u hu
    exact hd.trans_le (limit_le H J ca cb ht hu)
  · intro d hd
    obtain ⟨x,hx,eq,_⟩ := H.attained (residual_continuous ca b B) ht
    obtain ⟨y,hy,lt⟩ := residual_lt (a:=a) (b:=b) (x:=x) J.base_nonempty (eq.trans_lt hd)
    filter_upwards [eventually_ge_atTop s,eventually_ge_atTop (k y)] with u hu le
    exact (T.le_cost_at (score_continuous ca cb) hu (x:=(x,y)) ⟨⟨hx,hy⟩,le⟩).trans_lt lt

theorem bounded_lt_iff (H : Tail A h r) (J : Tail B k s)
    (ca : Continuous a) (cb : Continuous b) (ht : r ≤ t) (hu : s ≤ u) (d : ℝ) :
    bounded A B h k a b t u < d ↔
      ∃ x ∈ cut A h t, ∃ y ∈ cut B k u, score a b (x,y) < d := by
  have T := J.product (H.compact t ht) (H.nonempty ht)
  constructor
  · intro lt
    obtain ⟨⟨x,y⟩,⟨⟨hx,hy⟩,le⟩,eq,_⟩ := T.attained (score_continuous ca cb) hu
    exact ⟨x,hx,y,⟨hy,le⟩,eq.trans_lt lt⟩
  · rintro ⟨x,hx,y,⟨hy,le⟩,lt⟩
    exact (T.le_cost_at (score_continuous ca cb) hu (x:=(x,y)) ⟨⟨hx,hy⟩,le⟩).trans_lt lt

#print axioms limit_zero_iff
#print axioms bounded_tendsto
#print axioms bounded_lt_iff
end
end FiniteDrawing.FiniteZero.ContactRadius
