import SolverSweepPolynomialGap

namespace Bridge.Workspace.Envelope
open Filter Topology Finset FiniteDrawing.FiniteZero.Thom Extremum
noncomputable section

theorem no_interval {d : ℕ} {g : ℕ → ℝ} {v : ℝ}
    (zero : ∀ᶠ t in 𝓝 v, value d g t = 0) (i : ℕ) (hi : i ≤ d) : g i = 0 := by
  by_contra ne
  obtain ⟨a,b,mem,sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp zero
  exact Set.Ioo_infinite (lt_trans mem.1 mem.2)
    ((root_count (f:=g) ⟨i,hi,ne⟩).1.subset sub)

set_option maxHeartbeats 500000 in
theorem no_region {M N : ℕ} {g : ℕ → ℕ → ℝ} {v t : ℝ}
    (zero : ∀ᶠ w : ℝ × ℝ in 𝓝 (v,t), twoValue N M g w.1 w.2 = 0)
    (b : ℕ) (hb : b ≤ N) (i : ℕ) (hi : i ≤ M) : g b i = 0 := by
  obtain ⟨U,hu,V,hv,ok⟩ := mem_nhds_prod_iff.mp zero
  refine no_interval (g:=g b) (d:=M) (v:=v) ?_ i hi
  filter_upwards [hu] with x hx
  refine no_interval (v:=t) (g:=fun j => value M (g j) x) ?_ b hb
  filter_upwards [hv] with y hy
  change twoValue N M g x y = 0
  exact ok (show (x,y) ∈ U ×ˢ V from ⟨hx,hy⟩)

theorem recover {K j D M N : ℕ} {g : ℕ → ℕ → ℝ} {C : ℕ → ℝ × ℝ → ℝ} {a : ℝ}
    (hj : j ≤ K) (hc : ∀ b, Continuous (C b))
    (low : ∀ b < j, ∀ x, C b x = 0) (ha : a ≠ 0)
    (nz : ∃ b ≤ N, ∃ i ≤ M, g b i ≠ 0)
    (law : ∀ x : ℝ × ℝ, ∃ y : ℝ,
      value K (fun b => C b x) y = 0 ∧ y^(D+1) = a * twoValue N M g x.1 x.2)
    (v t : ℝ) (zero : twoValue N M g v t = 0) : C j (v,t) = 0 := by
  by_contra fail
  let R (w : (ℝ × ℝ) × ℝ) := ∑ b ∈ range (K+1), C b w.1 * w.2 ^ (b-j)
  have cont : Continuous R := continuous_finsetSum _ fun b _ =>
    ((hc b).comp continuous_fst).mul (continuous_snd.pow _)
  have good : R ((v,t),0) ≠ 0 := by
    unfold R
    rw [sum_eq_single_of_mem j (mem_range.mpr (Nat.lt_succ_of_le hj))]
    · simpa using fail
    · intro b _ neq
      rcases lt_or_gt_of_ne neq with lt|gt
      · simp [low b lt]
      · simp [zero_pow (Nat.sub_pos_of_lt gt).ne']
  obtain ⟨δ,pos,sub⟩ := Metric.isOpen_iff.mp (isOpen_ne_fun cont continuous_const) ((v,t),0) good
  have cg : Continuous (fun w : ℝ × ℝ => |a * twoValue N M g w.1 w.2|) :=
    by
      change Continuous (fun w : ℝ × ℝ => |a * (∑ b ∈ range (N+1), value M (g b) w.1 * w.2^b)|)
      apply Continuous.abs
      apply Continuous.mul continuous_const
      exact continuous_finsetSum (range (N+1)) (f:=fun b (w : ℝ × ℝ) => value M (g b) w.1 * w.2^b)
        fun b _ => ((value_cont M (g b)).comp continuous_fst).mul (continuous_snd.pow b)
  have small : ∀ᶠ w : ℝ × ℝ in 𝓝 (v,t), |a * twoValue N M g w.1 w.2| < δ^(D+1) :=
    cg.continuousAt.eventually (gt_mem_nhds (by
      change |a * twoValue N M g v t| < _
      rw [zero,mul_zero,abs_zero]
      exact pow_pos pos _))
  have region : ∀ᶠ w : ℝ × ℝ in 𝓝 (v,t), twoValue N M g w.1 w.2 = 0 := by
    filter_upwards [small,Metric.ball_mem_nhds (v,t) pos] with x sm hx
    obtain ⟨y,root,test⟩ := law x
    rw [← test,abs_pow] at sm
    have lt : |y| < δ := lt_of_not_ge fun h => sm.not_ge (pow_le_pow_left₀ pos.le h _)
    have ne : R (x,y) ≠ 0 := by
      apply sub
      rw [Metric.mem_ball,Prod.dist_eq,max_lt_iff]
      exact ⟨hx,by simpa [Real.dist_eq] using lt⟩
    have eq : R (x,y) * y^j = value K (fun b => C b x) y := by
      unfold R value
      rw [sum_mul]
      apply sum_congr rfl
      intro b _
      by_cases h : b < j
      · simp [low b h]
      · rw [mul_assoc,← pow_add,Nat.sub_add_cancel (not_lt.mp h)]
    have yz : y = 0 := by_contra fun hy =>
      mul_ne_zero ne (pow_ne_zero _ hy) (eq.trans root)
    rw [yz,zero_pow (Nat.succ_ne_zero _)] at test
    exact (mul_eq_zero.mp test.symm).resolve_left ha
  obtain ⟨b,hb,i,hi,ne⟩ := nz
  exact ne (no_region region b hb i hi)

#print axioms recover
end
end Bridge.Workspace.Envelope
