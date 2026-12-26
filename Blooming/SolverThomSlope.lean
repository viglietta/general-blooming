import SolverCritical

namespace FiniteDrawing.FiniteZero.Thom
open Finset Filter Topology Set
noncomputable section

def value (d : ℕ) (f : ℕ → ℝ) (x : ℝ) := ∑ i ∈ range (d+1), f i * x^i

def diff (f : ℕ → ℝ) (i : ℕ) := f (i+1) * ((i+1 : ℕ) : ℝ)

def jet (d : ℕ) (f : ℕ → ℝ) (j : ℕ) := value (d-j) (diff^[j] f)

theorem value_cont (d : ℕ) (f : ℕ → ℝ) : Continuous (value d f) :=
  continuous_finsetSum _ fun _ _ => continuous_const.mul (continuous_id.pow _)

theorem jet_zero (d : ℕ) (f : ℕ → ℝ) : jet d f 0 = value d f := rfl

theorem jet_succ (d : ℕ) (f : ℕ → ℝ) (j : ℕ) :
    jet (d+1) f (j+1) = jet d (diff f) j := by
  rw [jet,jet,Nat.add_sub_add_right,Function.iterate_succ_apply]

private def quotient (d : ℕ) (f : ℕ → ℝ) (x t : ℝ) :=
  ∑ i ∈ range (d+1), f (i+1) * Slope.power x (i+1) t

private theorem quotient_cont (d : ℕ) (f : ℕ → ℝ) (x : ℝ) :
    Continuous (quotient d f x) :=
  continuous_finsetSum _ fun i _ => continuous_const.mul (Slope.power_continuous x (i+1))

private theorem quotient_zero (d : ℕ) (f : ℕ → ℝ) (x : ℝ) :
    quotient d f x 0 = value d (diff f) x := by
  simp only [quotient,value,diff,Slope.power_zero,mul_assoc]

private theorem shift (d : ℕ) (f : ℕ → ℝ) (x t : ℝ) :
    value (d+1) f (x+t) = value (d+1) f x + t * quotient d f x t := by
  unfold value quotient
  rw [sum_range_succ' _ (d+1),sum_range_succ' _ (d+1),pow_zero,pow_zero,
    add_right_comm _ (f 0 * 1) _,Finset.mul_sum,
    ← sum_add_distrib]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [Slope.power_eq]
  ring

theorem value_slope (d : ℕ) (f : ℕ → ℝ) (x : ℝ) :
    ∃ q : ℝ → ℝ, Continuous q ∧ q 0 = value d (diff f) x ∧
      ∀ t, value (d+1) f (x+t) = value (d+1) f x + t*q t :=
  ⟨quotient d f x,quotient_cont _ _ _,quotient_zero _ _ _,shift _ _ _⟩

private theorem increasing {v : ℝ → ℝ} (hv : Continuous v) {a b : ℝ} (lt : a < b)
    (q : ℝ → ℝ → ℝ) (hc : ∀ x, Continuous (q x))
    (e : ∀ x t, v (x+t) = v x + t * q x t) (hp : ∀ x ∈ Icc a b, 0 < q x 0) :
    v a < v b := by
  have improve (x : ℝ) (hx : x ∈ Icc a b) (l : x < b) :
      ∃ z ∈ Icc a b, v x < v z := by
    have h : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t ∧ t < b-x ∧ 0 < q x t := by
      have small : ∀ᶠ t in 𝓝 (0 : ℝ), t < b-x := gt_mem_nhds (sub_pos.mpr l)
      have pos : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < q x t :=
        ((hc x).tendsto 0).eventually (lt_mem_nhds (hp x hx))
      filter_upwards [self_mem_nhdsWithin,(small.and pos).filter_mono nhdsWithin_le_nhds]
        with t ht hq
      exact ⟨ht,hq⟩
    obtain ⟨t,ht,bt,pt⟩ := h.exists
    refine ⟨x+t,⟨hx.1.trans (le_add_of_nonneg_right ht.le),by linarith⟩,?_⟩
    rw [e]
    exact lt_add_of_pos_right _ (mul_pos ht pt)
  obtain ⟨c,hc,maximal⟩ := isCompact_Icc.exists_isMaxOn ⟨a,Set.left_mem_Icc.mpr lt.le⟩ hv.continuousOn
  have eq : c = b := by
    refine hc.2.eq_or_lt.resolve_right (fun l => ?_)
    obtain ⟨z,hz,best⟩ := improve c hc l
    exact best.not_ge (maximal hz)
  obtain ⟨z,hz,best⟩ := improve a (Set.left_mem_Icc.mpr lt.le) lt
  rw [← eq]
  exact best.trans_le (maximal hz)

theorem value_increasing {a b : ℝ} {f : ℕ → ℝ} {d : ℕ} (lt : a < b)
    (pos : ∀ x ∈ Icc a b, 0 < value d (diff f) x) :
    value (d+1) f a < value (d+1) f b :=
  increasing (value_cont _ _) lt (quotient d f) (quotient_cont _ _) (shift _ _)
    (fun x hx => by rw [quotient_zero]; exact pos x hx)

theorem value_decreasing {a b : ℝ} {f : ℕ → ℝ} {d : ℕ} (lt : a < b)
    (neg : ∀ x ∈ Icc a b, value d (diff f) x < 0) :
    value (d+1) f b < value (d+1) f a := by
  apply neg_lt_neg_iff.mp
  apply increasing (value_cont (d+1) f).neg lt (fun x t => -quotient d f x t)
    (fun x => (quotient_cont _ _ x).neg)
  · intro x t
    simp only [Pi.neg_apply,shift]
    ring
  · intro x hx
    rw [quotient_zero,neg_pos]
    exact neg x hx

end
#print axioms value_increasing
#print axioms value_decreasing
end FiniteDrawing.FiniteZero.Thom
