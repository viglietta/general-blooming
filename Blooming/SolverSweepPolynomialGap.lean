import SolverSweepGap
import SolverExtremumFamily

namespace FiniteDrawing.FiniteZero.Sweep
open Filter Topology Finset Thom Bridge.Workspace.Extremum
noncomputable section

variable {d N : ℕ} {g : ℕ → ℕ → ℝ}

theorem two_gap_at {j : ℕ} {a : ℝ} (hj : j ≤ N)
    (low : ∀ b < j, ∀ i ≤ d, g b i = 0) (nz : value d (g j) a ≠ 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ t in 𝓝 a, ∀ v, 0 < v → v < δ → twoValue N d g t v ≠ 0 := by
  let R (z : ℝ × ℝ) := ∑ b ∈ range (N+1), value d (g b) z.1 * z.2 ^ (b-j)
  have cont : Continuous R := continuous_finsetSum _ fun b _ =>
    ((value_cont d _).comp continuous_fst).mul (continuous_snd.pow _)
  have zero (b : ℕ) (hb : b < j) (t : ℝ) : value d (g b) t = 0 :=
    sum_eq_zero fun i hi => by rw [low b hb i (Nat.le_of_lt_succ (mem_range.mp hi)),zero_mul]
  have eq (t v : ℝ) : twoValue N d g t v = R (t,v) * v^j := by
    unfold twoValue R value
    rw [sum_mul]
    apply sum_congr rfl
    intro b _
    by_cases h : b < j
    · change value d (g b) t * v ^ b = value d (g b) t * v ^ (b-j) * v ^ j
      rw [zero b h t,zero_mul,zero_mul,zero_mul]
    · rw [mul_assoc,← pow_add,Nat.sub_add_cancel (not_lt.mp h)]
  have good : R (a,0) ≠ 0 := by
    unfold R
    rw [sum_eq_single_of_mem j (mem_range.mpr (Nat.lt_succ_of_le hj))]
    · simpa using nz
    · intro b _ ne
      rcases lt_or_gt_of_ne ne with lt|gt
      · simp [zero b lt]
      · simp [zero_pow (Nat.sub_pos_of_lt gt).ne']
  obtain ⟨δ,pos,sub⟩ := Metric.isOpen_iff.mp (isOpen_ne_fun cont continuous_const) (a,0) good
  refine ⟨δ,pos,?_⟩
  filter_upwards [Metric.ball_mem_nhds a pos] with t ht
  intro v hp hv
  rw [eq]
  apply mul_ne_zero _ (pow_ne_zero _ hp.ne')
  apply sub
  rw [Metric.mem_ball,Prod.dist_eq,max_lt_iff]
  exact ⟨ht,by simpa [Real.dist_eq,abs_of_pos hp] using hv⟩

theorem two_gap (nz : ∃ b ≤ N, ∃ i ≤ d, g b i ≠ 0) :
    ∃ E : Set ℝ, E.Finite ∧ E.ncard ≤ d ∧ ∀ a ∉ E,
      ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ t in 𝓝 a, ∀ v, 0 < v → v < δ → twoValue N d g t v ≠ 0 := by
  classical
  let rows := (range (N+1)).filter (fun b => ∃ i ≤ d, g b i ≠ 0)
  have mem (b) : b ∈ rows ↔ b ≤ N ∧ ∃ i ≤ d, g b i ≠ 0 := by
    simp [rows]
  obtain ⟨b,hb,nz⟩ := nz
  obtain ⟨j,hj,small⟩ := exists_min_image rows id ⟨b,(mem b).mpr ⟨hb,nz⟩⟩
  obtain ⟨le,good⟩ := (mem j).mp hj
  have below (a : ℕ) (ha : a < j) (i : ℕ) (hi : i ≤ d) : g a i = 0 := by
    by_contra ne
    exact ha.not_ge (small a ((mem a).mpr ⟨ha.le.trans le,i,hi,ne⟩))
  have roots := root_count (d:=d) (f:=g j) good
  exact ⟨_,roots.1,roots.2,fun a h => two_gap_at le below h⟩

variable {X : Type} [MetricSpace X] {K : Set X} {t : X → ℝ} {H : X × X → ℝ}

theorem gap_cuts (comp : IsCompact K) (cont : ContinuousOn t K)
    (hc : Continuous H) (zero : ∀ x, H (x,x) = 0) (pos : ∀ z : X × X, z.1 ≠ z.2 → 0 < H z)
    (nz : ∃ b ≤ N, ∃ i ≤ d, g b i ≠ 0)
    (law : ∀ a v, LocalMinimum (fiber K t a) H v → twoValue N d g a v = 0) :
    ∃ E : Set ℝ, E.Finite ∧ E.ncard ≤ d ∧ Gap K t Eᶜ := by
  obtain ⟨E,fin,size,good⟩ := two_gap nz
  refine ⟨E,fin,size,gap_of_minima comp cont hc zero pos ?_⟩
  intro a ha
  obtain ⟨δ,hδ,ok⟩ := good a ha
  exact ⟨δ,hδ,ok.mono (fun b clear v vp vs min => clear v vp vs (law b v min))⟩

end
#print axioms gap_cuts
end FiniteDrawing.FiniteZero.Sweep
