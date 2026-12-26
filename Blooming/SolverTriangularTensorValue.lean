import SolverValueGap
import SolverTriangularTensorLaw

namespace Bridge.Workspace.Triangular.Tensor
open Finset Filter Topology Extremum
noncomputable section

variable {D : ℕ} {g : ℕ → ℝ → ℝ} {a : ℝ}

theorem last_nonzero (nz : ∃ t, g 0 t ≠ 0) (D : ℕ) :
    ∃ b ≤ D, (∃ t, g b t ≠ 0) ∧ ∀ j ≤ D, b < j → ∀ t, g j t = 0 := by
  classical
  let F := (range (D+1)).filter fun j => ∃ t, g j t ≠ 0
  have mem (j) : j ∈ F ↔ j ≤ D ∧ ∃ t, g j t ≠ 0 := by simp [F]
  obtain ⟨b,hb,hi⟩ := exists_max_image F id ⟨0,(mem 0).mpr ⟨Nat.zero_le _,nz⟩⟩
  obtain ⟨le,yes⟩ := (mem b).mp hb
  refine ⟨b,le,yes,fun j hj lt t => ?_⟩
  by_contra ne
  exact lt.not_ge (hi j ((mem j).mpr ⟨hj,t,ne⟩))

def equation (D : ℕ) (g : ℕ → ℝ → ℝ) (t v : ℝ) :=
  ∑ l ∈ range (D+1), g l t * v^(D-l)

theorem equation_gap (cont : ∀ j ≤ D, Continuous (g j)) (nz : ∃ t, g 0 t ≠ 0)
    (clear : ∀ j ≤ D, (∃ t, g j t ≠ 0) → g j a ≠ 0) :
    ValueGap (fun t v => equation D g t v = 0) a := by
  obtain ⟨b,le,yes,above⟩ := last_nonzero nz D
  let H := fun w : ℝ × ℝ => equation b g w.1 w.2
  have c : Continuous H := continuous_finsetSum _ fun j hj =>
    ((cont j ((Nat.le_of_lt_succ (mem_range.mp hj)).trans le)).comp continuous_fst).mul
      (continuous_snd.pow _)
  have nonzero : H (a,0) ≠ 0 := by
    change equation b g a 0 ≠ 0
    unfold equation
    rw [sum_eq_single_of_mem b (mem_range.mpr (Nat.lt_succ_self b))]
    · simpa only [Nat.sub_self,pow_zero,mul_one] using clear b le yes
    · intro j hj ne
      have lt := mem_range.mp hj
      rw [zero_pow (show b-j ≠ 0 by omega),mul_zero]
  obtain ⟨r,hr,inside⟩ := Metric.mem_nhds_iff.mp (c.continuousAt.eventually_ne nonzero)
  refine ⟨r,hr,?_⟩
  filter_upwards [Metric.ball_mem_nhds a hr] with t ht
  intro v zero ne
  by_contra! lt
  have h : H (t,v) ≠ 0 := inside (show (t,v) ∈ Metric.ball (a,0) r by
    rw [Metric.mem_ball,Prod.dist_eq,max_lt_iff]
    exact ⟨ht,by simpa [Real.dist_eq] using lt⟩)
  apply mul_ne_zero h (pow_ne_zero (D-b) ne)
  refine Eq.trans ?_ zero
  change equation b g t v * v ^ (D-b) = equation D g t v
  unfold equation
  rw [sum_mul]
  refine Eq.trans ?_ (sum_subset (range_mono (Nat.succ_le_succ le)) ?_)
  · refine sum_congr rfl fun j hj => ?_
    have lt' := mem_range.mp hj
    rw [mul_assoc,← pow_add,show b-j+(D-b) = D-j by omega]
  · intro j hj out
    have hj' := mem_range.mp hj
    have low := mt mem_range.mpr out
    rw [above j (by omega) (by omega),zero_mul]

#print axioms equation_gap
end
end Bridge.Workspace.Triangular.Tensor
