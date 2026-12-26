import SolverThomHash

namespace FiniteDrawing.FiniteZero.Thom.Branch
open Set Filter Topology
noncomputable section

def Gap (d : ℕ) (f : ℝ → ℕ → ℝ) (a : ℝ) (r s : ℕ) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ t in 𝓝 a, ∀ y : ℝ, jet d (f t) s y = 0 →
    jet d (f t) r y ≠ 0 → ε ≤ |jet d (f t) r y|

structure Stable (d : ℕ) (f : ℝ → ℕ → ℝ) (I : Set ℝ) : Prop where
  op : IsOpen I
  cont : ∀ j ≤ d, ContinuousOn (fun t => f t j) I
  lead : ∀ t ∈ I, f t d ≠ 0
  gap : ∀ t ∈ I, ∀ r ≤ d, ∀ s ≤ d, Gap d f t r s

variable {d r s : ℕ} {f : ℝ → ℕ → ℝ} {I : Set ℝ} {a x : ℝ}

theorem value_joint (d : ℕ) (f : ℝ → ℕ → ℝ) (a x : ℝ)
    (c : ∀ j ≤ d, ContinuousAt (fun t => f t j) a) :
    ContinuousAt (fun p : ℝ × ℝ => value d (f p.1) p.2) (a,x) := by
  induction d with
  | zero =>
    simp only [value,Nat.zero_add,Finset.sum_range_one,pow_zero,mul_one]
    exact (c 0 le_rfl).comp (x := (a,x)) (f := fun z : ℝ × ℝ => z.1) continuous_fst.continuousAt
  | succ d ih =>
    have h := ih (fun j hj => c j (Nat.le_succ_of_le hj))
    have term : ContinuousAt (fun p : ℝ × ℝ => f p.1 (d+1)) (a,x) :=
      (c (d+1) le_rfl).comp (x := (a,x)) (f := fun z : ℝ × ℝ => z.1) continuous_fst.continuousAt
    simp only [value,Finset.sum_range_succ _ (d+1)]
    exact h.add (term.mul (continuous_snd.continuousAt.pow _))

theorem Stable.joint (h : Stable d f I) (ha : a ∈ I) (hr : r ≤ d) (x : ℝ) :
    ContinuousAt (fun p : ℝ × ℝ => jet d (f p.1) r p.2) (a,x) := by
  apply value_joint (d-r) (fun t => diff^[r] (f t)) a x
  intro j hj
  simp only [iterate_diff]
  exact ((h.cont (j+r) (by omega)).continuousAt (h.op.mem_nhds ha)).mul continuousAt_const

theorem Stable.keep_zero (h : Stable d f I) (ha : a ∈ I) (hr : r ≤ d) (hs : s ≤ d)
    (z : jet d (f a) r x = 0) :
    ∀ᶠ p : ℝ × ℝ in 𝓝 (a,x), jet d (f p.1) s p.2 = 0 → jet d (f p.1) r p.2 = 0 := by
  obtain ⟨ε,pos,sep⟩ := h.gap a ha r hr s hs
  have small : ∀ᶠ p : ℝ × ℝ in 𝓝 (a,x), |jet d (f p.1) r p.2| < ε :=
    (h.joint ha hr x).abs.eventually (gt_mem_nhds (by simpa only [z,abs_zero] using pos))
  filter_upwards [small,(continuous_fst.tendsto (a,x)).eventually sep] with p lt bound
  exact fun root => by_contra fun ne => lt.not_ge (bound p.2 root ne)

theorem Stable.keep_sign (h : Stable d f I) (ha : a ∈ I) (hr : r ≤ d) (x : ℝ) :
    ∀ᶠ p : ℝ × ℝ in 𝓝 (a,x), value d (f p.1) p.2 = 0 →
      sign (jet d (f p.1) r p.2) = sign (jet d (f a) r x) := by
  rcases lt_trichotomy (jet d (f a) r x) 0 with neg|zero|pos
  · filter_upwards [(h.joint ha hr x).eventually (gt_mem_nhds neg)] with p hp
    simp [sign,neg,hp]
  · filter_upwards [h.keep_zero ha hr (Nat.zero_le _) zero] with p keep
    exact fun root => congrArg sign ((keep root).trans zero.symm)
  · filter_upwards [(h.joint ha hr x).eventually (lt_mem_nhds pos)] with p hp
    simp [sign,pos.not_gt,pos.ne',hp.not_gt,hp.ne']

theorem Stable.keep_signature (h : Stable d f I) (ha : a ∈ I) (x : ℝ) :
    ∀ᶠ p : ℝ × ℝ in 𝓝 (a,x), value d (f p.1) p.2 = 0 →
      signature d (f p.1) p.2 = signature d (f a) x := by
  have all := eventually_all.mpr (fun j : Fin d => h.keep_sign ha (Nat.succ_le_of_lt j.isLt) x)
  filter_upwards [all] with p hp
  exact fun root => funext fun j => hp j root

theorem top_ne (lead : f a d ≠ 0) (x : ℝ) : jet d (f a) d x ≠ 0 := by
  have prod : (∏ k ∈ Finset.range d, ((k+1 : ℕ) : ℝ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun k _ => by positivity
  simpa [jet,value,iterate_diff] using mul_ne_zero lead prod

theorem last_zero (lead : f a d ≠ 0) (root : value d (f a) x = 0) :
    ∃ r < d, jet d (f a) r x = 0 ∧ jet d (f a) (r+1) x ≠ 0 := by
  let Z := (Finset.range (d+1)).filter (fun j => jet d (f a) j x = 0)
  have init : 0 ∈ Z := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.succ_pos _),root⟩
  let r := Z.max' ⟨0,init⟩
  have hr : r ∈ Z := Finset.max'_mem _ _
  obtain ⟨le,eq⟩ := Finset.mem_filter.mp hr
  have lt : r < d := lt_of_le_of_ne (Nat.le_of_lt_succ (Finset.mem_range.mp le))
    (fun e => top_ne lead x (e ▸ eq))
  refine ⟨r,lt,eq,fun z => ?_⟩
  have big : r+1 ∈ Z := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.succ_lt_succ lt),z⟩
  exact Nat.not_succ_le_self _ (Finset.le_max' Z _ big)

theorem simple_cross {F : ℕ → ℝ} {U : Set ℝ} (hr : r < d)
    (z : jet d F r x = 0) (ne : jet d F (r+1) x ≠ 0) (near : U ∈ 𝓝 x) :
    ∃ l ∈ U, ∃ u ∈ U, jet d F r l < 0 ∧ 0 < jet d F r u := by
  let m := d-(r+1)
  have e : d-r = m+1 := by unfold m; omega
  have deriv : jet d F (r+1) x = value m (diff (diff^[r] F)) x := by
    rw [jet,Function.iterate_succ_apply']
  have eq : jet d F r = value (m+1) (diff^[r] F) := by rw [jet,e]
  obtain ⟨q,c,q0,shift⟩ := value_slope m (diff^[r] F) x
  rw [← eq] at shift
  have val (t) : jet d F r (x+t) = t*q t := by rw [shift,z,zero_add]
  have small : ∀ᶠ t in 𝓝 (0 : ℝ), x+t ∈ U :=
    (continuous_const.add continuous_id).continuousAt.eventually (by simpa)
  have low : ∀ᶠ t in 𝓝[<] (0 : ℝ), t < 0 := self_mem_nhdsWithin
  have high : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  have nz : q 0 ≠ 0 := by rwa [q0,← deriv]
  rcases lt_or_gt_of_ne nz with neg|pos
  · have bound := small.and ((c.tendsto 0).eventually (gt_mem_nhds neg))
    obtain ⟨l,hl,lu,ln⟩ := (low.and (bound.filter_mono nhdsWithin_le_nhds)).exists
    obtain ⟨u,hu,uu,un⟩ := (high.and (bound.filter_mono nhdsWithin_le_nhds)).exists
    exact ⟨_,uu,_,lu,by rw [val]; exact mul_neg_of_pos_of_neg hu un,
      by rw [val]; exact mul_pos_of_neg_of_neg hl ln⟩
  · have bound := small.and ((c.tendsto 0).eventually (lt_mem_nhds pos))
    obtain ⟨l,hl,lu,lp⟩ := (low.and (bound.filter_mono nhdsWithin_le_nhds)).exists
    obtain ⟨u,hu,uu,up⟩ := (high.and (bound.filter_mono nhdsWithin_le_nhds)).exists
    exact ⟨_,lu,_,uu,by rw [val]; exact mul_neg_of_neg_of_pos hl lp,
      by rw [val]; exact mul_pos hu up⟩

theorem Stable.at_fixed (h : Stable d f I) (ha : a ∈ I) (hr : r ≤ d) (x : ℝ) :
    ContinuousAt (fun t => jet d (f t) r x) a :=
  (h.joint ha hr x).comp (f := fun t : ℝ => (t,x)) (continuous_id.prodMk continuous_const).continuousAt

theorem Stable.hit (h : Stable d f I) (ha : a ∈ I) (root : value d (f a) x = 0)
    {U : Set ℝ} (near : U ∈ 𝓝 x) :
    ∀ᶠ t in 𝓝 a, ∃ y ∈ U, value d (f t) y = 0 ∧
      signature d (f t) y = signature d (f a) x := by
  obtain ⟨r,le,z,ne⟩ := last_zero (h.lead a ha) root
  have keep := h.keep_zero ha (Nat.zero_le d) le.le (show jet d (f a) 0 x = 0 from root)
  obtain ⟨A,ha',B,hb,ok⟩ := mem_nhds_prod_iff.mp (keep.and (h.keep_signature ha x))
  obtain ⟨l,u,bet,sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp (inter_mem near hb)
  obtain ⟨v,hv,w,hw,neg,pos⟩ := simple_cross le z ne (isOpen_Ioo.mem_nhds bet)
  filter_upwards [ha',(h.at_fixed ha le.le v).eventually (gt_mem_nhds neg),
    (h.at_fixed ha le.le w).eventually (lt_mem_nhds pos)] with t ht htneg htpos
  obtain ⟨y,hy,eq⟩ := isPreconnected_Ioo.intermediate_value hv hw
    (show ContinuousOn (jet d (f t) r) (Ioo l u) from (value_cont _ _).continuousOn)
    (show (0:ℝ) ∈ Icc (jet d (f t) r v) (jet d (f t) r w) from ⟨htneg.le,htpos.le⟩)
  have pair := ok (show (t,y) ∈ A ×ˢ B from ⟨ht,(sub hy).2⟩)
  exact ⟨y,(sub hy).1,pair.1 eq,pair.2 (pair.1 eq)⟩

#print axioms Stable.hit
end
end FiniteDrawing.FiniteZero.Thom.Branch
