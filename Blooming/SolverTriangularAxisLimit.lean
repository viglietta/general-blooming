import SolverTriangularAxisJet

namespace Bridge.Workspace.Triangular.LocalAxis
open FiniteDrawing.FiniteZero.Thom Filter Topology Set
noncomputable section

open BandLimit (divide_at)
open Finset
variable {M N : ℕ} {g : ℕ → ℕ → ℝ} {a b : ℝ}

theorem limit {Y : Type} {F : Filter Y} [F.NeBot] {t y : Y → ℝ}
    (live : Live M N g) (ht : Tendsto t F (𝓝 a)) (hy : Tendsto y F (𝓝 b))
    (ne : ∀ᶠ i in F, t i ≠ a)
    (h : ∀ᶠ i in F, Extremum.twoValue N M g (t i) (y i) = 0) :
    ∃ r ≤ M, (∃ t, endpoint M N g r a t ≠ 0) ∧ endpoint M N g r a b = 0 := by
  obtain ⟨r,hr,yes,low⟩ := order_exists live a
  refine ⟨r,hr,yes,?_⟩
  have split (j : ℕ) : ∃ u : ℝ → ℝ, Continuous u ∧ (j ≤ N →
      u a = (derivative^[r] (row M (g j))).eval a / BandLimit.factor r ∧
      ∀ x, (row M (g j)).eval x = (x-a)^r * u x) := by
    by_cases hj : j ≤ N
    · obtain ⟨u,hu,l,s⟩ := divide_at (p:=row M (g j)) (a:=a) (r:=r)
        (fun _ lt => low _ lt j hj)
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
      value M (g j) (t i) * y i ^ j
    rw [← row_eval,(eq j (Nat.le_of_lt_succ (mem_range.mp hj))).2,mul_assoc]
  have z : H (a,b) = 0 :=
    tendsto_nhds_unique (((c.tendsto _).comp (ht.prodMk_nhds hy)).congr' zero) tendsto_const_nhds
  rw [← mul_zero (BandLimit.factor r),← z]
  unfold H
  rw [mul_sum, endpoint, value]
  apply Finset.sum_congr rfl
  intro j hj
  change jet M (g j) r a * b ^ j =
    BandLimit.factor r * (u j a * b ^ j)
  rw [(eq j (Nat.le_of_lt_succ (mem_range.mp hj))).1,← mul_assoc,
    mul_div_cancel₀ _ (BandLimit.factor_pos _).ne',row_jet hr]

theorem one_sided {I : Set ℝ} {y : ℝ → ℝ} (live : Live M N g) (out : a ∉ I) (lim : a ∈ closure I)
    (hy : Tendsto y (𝓝[I] a) (𝓝 b)) (h : ∀ t ∈ I, Extremum.twoValue N M g t (y t) = 0) :
    ∃ r ≤ M, (∃ t, endpoint M N g r a t ≠ 0) ∧ endpoint M N g r a b = 0 := by
  have : (𝓝[I] a).NeBot := mem_closure_iff_nhdsWithin_neBot.mp lim
  apply limit live (t:=id) (tendsto_id.mono_left nhdsWithin_le_nhds) hy
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact fun e => out (e ▸ ht)
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact h t ht

#print axioms limit
#print axioms one_sided

end
end Bridge.Workspace.Triangular.LocalAxis
