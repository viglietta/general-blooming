import DividerMotionBlueprint

noncomputable section
namespace SaddleShell.DividerMotion.Blueprint
open Set Real
open scoped Classical

variable {ι : Type} {μ η δ : ℝ} (R : Blueprint ι)

structure Good (μ η δ : ℝ) : Prop where
  small : μ ∈ Ioo (0:ℝ) (1/100)
  margin : ∀ i, (R.panel i).polygon.Margin μ
  far : 100*μ < η
  free : ∀ k : R.Slot, width μ * μ / 3 < R.offsets.shift k μ ∧
    |R.offsets.shift k μ| ≤ 3*μ^10/μ ∧ tilt (R.offsets.shift k μ) (depth μ) < δ
  thin : ∀ k j, depth μ ^ 2 <
    R.offsets.shift k μ * inset (R.joint j).start (depth μ) (depth μ)

theorem scale [Fintype ι] (hη : 0 < η) (hδ : 0 < δ) :
    ∃ μ, R.Good μ η δ := by
  choose ε he hm using fun i => (R.panel i).polygon.tolerance
  obtain ⟨k,_,hle⟩ := Finset.exists_min_image Finset.univ ε ⟨R.hub,Finset.mem_univ _⟩
  obtain ⟨μ,hμ,hf,hb,ht⟩ := R.offsets.all_small (fun j => (R.joint j).start)
    (fun j => (R.joint j).initial) (lt_min hη (he k)) hδ
  obtain ⟨a,b⟩ := lt_min_iff.mp hf
  exact ⟨μ,hμ,fun i => hm i μ ⟨hμ.1,
    (show μ ≤ ε k by linarith [hμ.1]).trans (hle _ (Finset.mem_univ i))⟩,a,hb,ht⟩

def shift (μ : ℝ) (i : ι) (v : (R.panel i).polygon.Vertex) :=
  R.value μ i (((R.panel i).polygon.labels (R.panel i).start).symm v)
def K (μ : ℝ) (i : ι) := (R.panel i).polygon.namedSide (R.panel i).start (R.shift μ i)

theorem eval (μ : ℝ) (i : ι) (k : (R.panel i).Edge) :
    (R.K μ i k).shift = R.value μ i k :=
  congrArg (R.value μ i) (((R.panel i).polygon.labels (R.panel i).start).symm_apply_apply k)

theorem basis (μ : ℝ) (i : ι) (k : (R.panel i).Edge) (P : Point) :
    sectionAt (R.K μ i k) P = sectionAt ((R.panel i).side k) P := by
  simp only [sectionAt,Side.slack,zero_mul,add_zero]
  rfl

def fixed (i : ι) : Option (R.panel i).Edge :=
  if h : i = R.hub then some (h.symm ▸ R.spare) else none

theorem fixed_hub : R.fixed R.hub = some R.spare := by simp [fixed]
theorem fixed_other (i : ι) (h : i ≠ R.hub) : R.fixed i = none :=
  dite_eq_right h

variable {R}
namespace Good
variable (g : R.Good μ η δ)

include g in
theorem thick : 0 < depth μ := by
  have h := g.small.1
  unfold depth width
  positivity

include g in
theorem inset_bound (j : ι) :
    |-inset (R.joint j).start (depth μ) (depth μ)| ≤ 3*μ^10/μ := by
  have hm := g.small.1
  have ht := g.thick
  obtain ⟨a,b⟩ := (R.joint j).initial.size ht
  have le : inset (R.joint j).start (depth μ) (depth μ) ≤ 2 * depth μ := by nlinarith
  rw [abs_neg,abs_of_pos a]
  refine le.trans ?_
  have hl : μ ≤ 1 := by linarith [g.small.2]
  have h1 : depth μ ≤ μ^10 := by
    unfold depth width
    rw [sq]
    exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ hm.le hl)
  rw [le_div_iff₀ hm]
  linarith [mul_le_of_le_one_right ht.le hl,pow_pos hm 10]

include g in
theorem bounded (i : ι) (k : (R.panel i).Edge) : |R.value μ i k| ≤ 3*μ^10/μ := by
  unfold value
  split
  · exact (g.free _).2.1
  · exact g.inset_bound _

include g in
theorem positive (i : ι) (k : (R.panel i).Edge) :
    0 < (R.K μ i k).shift ↔ R.hinge i k = none := by
  rw [R.eval,value]
  cases e : R.hinge i k with
  | none =>
    have hm := g.small.1
    exact iff_of_true (lt_trans (by unfold width; positivity) (g.free _).1) rfl
  | some j =>
    have h := ((R.joint j).initial.size g.thick).1
    exact iff_of_false (not_lt.mpr (neg_nonpos.mpr h.le)) (by simp)

include g in
theorem free_shift (i : ι) (k : (R.panel i).Edge) (h : 0 < (R.K μ i k).shift) :
    (R.K μ i k).shift = R.offsets.shift ⟨i,k⟩ μ := by
  have he := (g.positive _ _).mp h
  rw [R.eval,value,he]

include g in
theorem tilt_bound (i : ι) (k : (R.panel i).Edge) (h : 0 < (R.K μ i k).shift) :
    tilt (R.K μ i k).shift (depth μ) < δ := by
  rw [g.free_shift i k h]
  exact (g.free _).2.2

include g in
theorem hub_free (k : (R.panel R.hub).Edge)
    (h : 0 < (R.K μ R.hub k).shift) : (R.K μ R.hub k).shift = width μ :=
  (R.eval _ _ _).trans (R.root_value ((g.positive _ _).mp h) _)

include g in
theorem legal (i : ι) : Panel.Bridge (R.K μ i) (R.fixed i) := by
  intro j hj
  by_cases hi : i = R.hub
  · subst i
    rw [R.fixed_hub] at hj
    obtain rfl := Option.some.inj hj
    have hp := (g.positive _ _).mpr R.bridge
    refine ⟨hp,fun k => ?_⟩
    rcases le_or_gt (R.K μ R.hub k).shift 0 with hk|hk
    · exact hk.trans hp.le
    · rw [g.hub_free k hk,g.hub_free R.spare hp]
  rw [R.fixed_other i hi] at hj
  contradiction

def plate (i : ι) : Plate μ (depth μ) where
  n := (R.panel i).polygon.n (R.panel i).start
  K := R.K μ i
  E := (R.panel i).frame
  F := (R.panel i).polygon.namedPanel _ (g.margin i) (R.shift μ i) (fun _ => g.bounded i _)
  thick := g.thick
  small := (thickness g.small (le_mul_of_one_le_left (sq_nonneg _)
    (le_add_of_nonneg_right (show 0 ≤ μ^4 by positivity)))).le
  fixed := R.fixed i
  legal := g.legal _

theorem front (i : ι) : (g.plate i).front = (R.panel i).front := by
  ext P
  constructor
  · rintro ⟨x,y,h,rfl⟩
    exact ⟨(x,y),((R.panel i).polygon.namedFront _ (R.shift μ i) _).mp h,rfl⟩
  · rintro ⟨⟨x,y⟩,h,rfl⟩
    exact ⟨x,y,((R.panel i).polygon.namedFront _ (R.shift μ i) (x,y)).mpr h,rfl⟩

theorem foot : (g.plate R.hub).foot = (R.panel R.hub).foot R.spare := by
  ext P
  have he : (g.plate R.hub).fixed = some R.spare := R.fixed_hub
  constructor
  · rintro ⟨j,hj,x,y,h,rfl⟩
    rw [he] at hj
    obtain rfl := Option.some.inj hj
    exact ⟨(x,y),((R.panel R.hub).polygon.namedFront _ (R.shift μ R.hub) _).mp h.1,
      (congrArg Prod.fst (R.basis μ R.hub _ (x,y,0))).symm.trans h.2,rfl⟩
  · rintro ⟨⟨x,y⟩,h,hh,rfl⟩
    exact ⟨R.spare,he,x,y,⟨((R.panel R.hub).polygon.namedFront _ (R.shift μ R.hub)
      (x,y)).mpr h,(congrArg Prod.fst (R.basis μ R.hub _ (x,y,0))).trans hh⟩,rfl⟩

theorem count (i : ι) : (g.plate i).n+1 = (R.panel i).polygon.verts.card :=
  (R.panel i).polygon.size _

theorem small_at (i : ι) (k : (R.panel i).Edge) (j : ι) (h : R.hinge i k = some j) :
    (g.plate i).Thin k := by
  intro e he
  change 0 < (R.K μ i e).shift at he
  change depth μ ^ 2 < (R.K μ i e).shift * (-(R.K μ i k).shift)
  rw [g.free_shift _ _ he,R.eval,value,h]
  simp only [neg_neg]
  exact g.thin _ j

end Good
#print axioms scale
#print axioms Good.plate
#print axioms Good.foot
end SaddleShell.DividerMotion.Blueprint
