import SolverBandLimitTable

namespace Bridge.Workspace.BandLimit
open FiniteDrawing.FiniteZero.Thom Filter Topology Set
noncomputable section

open Param (BivarNZ Bivariate)
open Finset
variable {M N : ℕ} {g : Polar.Table} {a b : ℝ}

theorem through {Y : Type} {F : Filter Y} [F.NeBot] {t y : Y → ℝ}
    (ht : Tendsto t F (𝓝 a)) (hy : Tendsto y F (𝓝 b))
    (ne : ∀ᶠ i in F, t i ≠ a)
    (h : ∀ᶠ i in F, Bivariate M N g (t i) (y i) = 0) :
    let r := order M N g a
    Bivariate (M-r) N (table g r) a b = 0 := by
  intro r
  have split (j : ℕ) : ∃ u : ℝ → ℝ, Continuous u ∧ (j ≤ N →
      u a = (derivative^[r] (row M g j)).eval a / factor r ∧
      ∀ x, (row M g j).eval x = (x-a)^r * u x) := by
    by_cases hj : j ≤ N
    · obtain ⟨u,hu,l,s⟩ := divide_at (p:=row M g j) (a:=a) (r:=r)
        (fun _ lt => lower lt j hj)
      exact ⟨u,hu,fun _ => ⟨l,s⟩⟩
    exact ⟨fun _ => 0,continuous_const,fun le => (hj le).elim⟩
  choose u cont eq using split
  let H := fun p : ℝ × ℝ => ∑ j ∈ range (N+1), u j p.1 * p.2 ^ j
  have c : Continuous H := continuous_finsetSum _ fun j _ =>
    ((cont j).comp continuous_fst).mul (continuous_snd.pow _)
  have zero : ∀ᶠ i in F, H (t i,y i) = 0 := by
    filter_upwards [ne,h] with i hi hz
    apply mul_left_cancel₀ (pow_ne_zero r (sub_ne_zero.mpr hi))
    unfold H
    rw [mul_zero,← hz,mul_sum]
    refine sum_congr rfl fun j hj => ?_
    change (t i-a)^r * (u j (t i) * y i ^ j) =
      value M (fun l => (g j l : ℝ)) (t i) * y i ^ j
    rw [← row_eval,(eq j (Nat.le_of_lt_succ (mem_range.mp hj))).2,mul_assoc]
  have z : H (a,b) = 0 :=
    tendsto_nhds_unique (((c.tendsto _).comp (ht.prodMk_nhds hy)).congr' zero) tendsto_const_nhds
  rw [← mul_zero (factor r),← z]
  unfold H
  rw [mul_sum, Bivariate, Extremum.twoValue, value]
  apply Finset.sum_congr rfl
  intro j hj
  change value (M-r) (fun l => (table g r j l : ℝ)) a * b ^ j =
    factor r * (u j a * b ^ j)
  rw [(eq j (Nat.le_of_lt_succ (mem_range.mp hj))).1,← mul_assoc,
    mul_div_cancel₀ _ (factor_pos _).ne',table_eval (show r ≤ M from order_le _ _ _ _)]

theorem one_sided {I : Set ℝ} {y : ℝ → ℝ} (out : a ∉ I) (lim : a ∈ closure I)
    (hy : Tendsto y (𝓝[I] a) (𝓝 b)) (h : ∀ t ∈ I, Bivariate M N g t (y t) = 0) :
    let r := order M N g a
    Bivariate (M-r) N (table g r) a b = 0 := by
  have : (𝓝[I] a).NeBot := mem_closure_iff_nhdsWithin_neBot.mp lim
  apply through (t:=id) (tendsto_id.mono_left nhdsWithin_le_nhds) hy
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact fun e => out (e ▸ ht)
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact h t ht

#print axioms through
#print axioms one_sided

end
end Bridge.Workspace.BandLimit
