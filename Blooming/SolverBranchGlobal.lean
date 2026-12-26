import SolverBranchSelect

namespace FiniteDrawing.FiniteZero.Thom.Branch
open Set Filter Topology
noncomputable section

variable {d : ℕ} {f : ℝ → ℕ → ℝ} {I : Set ℝ} {a x : ℝ} {s : Fin d → ℕ}

theorem rev_zero (d : ℕ) (F : ℕ → ℝ) : value d (fun i => F (d-i)) 0 = F d := by
  rw [value,Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (Nat.succ_pos _))]
  · simp
  · intro j _ ne
    rw [zero_pow ne,mul_zero]

theorem rev_value (d : ℕ) (F : ℕ → ℝ) (hx : x ≠ 0) :
    value d (fun i => F (d-i)) x⁻¹ = (x^d)⁻¹ * value d F x := by
  rw [value,← Finset.sum_range_reflect,value,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have le := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  rw [Nat.add_sub_cancel,Nat.sub_sub_self le,inv_pow_sub₀ hx le]
  ring

theorem Stable.bounded (h : Stable d f I) (ha : a ∈ I) :
    ∃ B : ℝ, ∀ᶠ t in 𝓝 a, ∀ z, value d (f t) z = 0 → z ∈ Icc (-B) B := by
  have c := value_joint d (fun t i => f t (d-i)) a 0 (fun j _ =>
    (h.cont (d-j) (Nat.sub_le _ _)).continuousAt (h.op.mem_nhds ha))
  have ne : ∀ᶠ p : ℝ × ℝ in 𝓝 (a,0), value d (fun i => f p.1 (d-i)) p.2 ≠ 0 :=
    c.eventually_ne (by rw [rev_zero]; exact h.lead _ ha)
  obtain ⟨U,hu,V,hv,ok⟩ := mem_nhds_prod_iff.mp ne
  obtain ⟨δ,pos,sub⟩ := Metric.mem_nhds_iff.mp hv
  refine ⟨δ⁻¹,?_⟩
  filter_upwards [hu] with t ht
  intro z hz
  change -δ⁻¹ ≤ z ∧ z ≤ δ⁻¹
  rw [← abs_le]
  by_contra! big
  have nz : 0 < |z| := (inv_pos.mpr pos).trans big
  have small : z⁻¹ ∈ Metric.ball (0 : ℝ) δ := by
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_inv]
    exact (inv_lt_comm₀ nz pos).mpr big
  have nz' : value d (fun i => f t (d-i)) z⁻¹ ≠ 0 :=
    ok (show (t,z⁻¹) ∈ U ×ˢ V from ⟨ht,sub small⟩)
  exact nz' (by rw [rev_value d (f t) (abs_pos.mp nz),hz,mul_zero])

theorem Stable.missing (h : Stable d f I) (ha : a ∈ I) (miss : ¬ Has d (f a) s) :
    ∀ᶠ t in 𝓝 a, ¬ Has d (f t) s := by
  obtain ⟨B,bound⟩ := h.bounded ha
  let P (t y : ℝ) := value d (f t) y = 0 → signature d (f t) y ≠ s
  have avoid : ∀ᶠ t in 𝓝 a, ∀ y ∈ Icc (-B) B, P t y := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro z _
    by_cases root : value d (f a) z = 0
    · filter_upwards [h.keep_signature ha z] with p sig
      exact fun r e => miss ⟨z,root,(sig r).symm.trans e⟩
    · filter_upwards [(h.joint ha (Nat.zero_le d) z).eventually_ne root] with p no
      exact fun r => (no r).elim
  filter_upwards [bound,avoid] with t bd bad
  rintro ⟨y,eq,hs⟩
  exact bad y (bd y eq) eq hs

theorem Stable.persist (h : Stable d f I) (conn : IsPreconnected I)
    (ha : a ∈ I) (hs : Has d (f a) s) : ∀ t ∈ I, Has d (f t) s := by
  let A := {t ∈ I | Has d (f t) s}
  let B := {t ∈ I | ¬ Has d (f t) s}
  have oa : IsOpen A := isOpen_iff_mem_nhds.mpr fun _ ht =>
    inter_mem (h.op.mem_nhds ht.1) (h.around ht.1 ht.2)
  have ob : IsOpen B := isOpen_iff_mem_nhds.mpr fun _ ht =>
    inter_mem (h.op.mem_nhds ht.1) (h.missing ht.1 ht.2)
  have dis : Disjoint A B := disjoint_left.mpr fun _ p q => q.2 p.2
  have sub : I ⊆ A ∪ B := by
    intro t ht
    exact (Classical.em (Has d (f t) s)).elim (fun p => .inl ⟨ht,p⟩) (fun p => .inr ⟨ht,p⟩)
  have all := conn.subset_left_of_subset_union oa ob dis sub ⟨a,ha,ha,hs⟩
  exact fun _ ht => (all ht).2

def transport (d : ℕ) (f : ℝ → ℕ → ℝ) (a x t : ℝ) :=
  chooseRoot d (f t) (signature d (f a) x)

theorem Stable.global_branch (h : Stable d f I) (conn : IsPreconnected I)
    (ha : a ∈ I) (root : value d (f a) x = 0) :
    ContinuousOn (transport d f a x) I ∧ transport d f a x a = x ∧
    ∀ t ∈ I, value d (f t) (transport d f a x t) = 0 ∧
      signature d (f t) (transport d f a x t) = signature d (f a) x := by
  have spec := h.persist conn ha (s := signature d (f a) x) ⟨x,root,rfl⟩
  exact ⟨fun t ht => (h.continuous_at ht (spec t ht)).continuousWithinAt,
    chooseRoot_eq (h.lead a ha) root rfl, fun t ht => (spec t ht).spec⟩

#print axioms Stable.global_branch
end
end FiniteDrawing.FiniteZero.Thom.Branch
