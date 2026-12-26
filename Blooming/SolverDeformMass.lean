import ShellBall

noncomputable section
namespace TriangleTree.Deform
open SaddleShell (Point)
open scoped NNReal Classical
open Metric Set
set_option maxHeartbeats 240000

variable {α : Type} [Fintype α] {K : Set (Set α)} {d : ℝ}
  {u v : α → ℝ} {p q : α → Point}

def total (u : α → ℝ) := ∑ i, u i

def place (p : α → Point) (u : α → ℝ) := ∑ i, u i • p i

structure Allowed (K : Set (Set α)) (u : α → ℝ) : Prop where
  pos : ∀ i, 0 ≤ u i
  localize : ∃ s ∈ K, ∀ i ∉ s, u i = 0

def Apart (u v : α → ℝ) := ∀ i, u i = 0 ∨ v i = 0

def rem (u v : α → ℝ) (i : α) := u i - min (u i) (v i)

omit [Fintype α] in
theorem Allowed.reduce (h : Allowed K u) (k : Allowed K v) : Allowed K (rem u v) := by
  obtain ⟨s,hs,b⟩ := h.localize
  refine ⟨fun i => sub_nonneg.mpr (min_le_left _ _),s,hs,fun i hi => ?_⟩
  rw [rem,b i hi,min_eq_left (k.pos i),sub_self]

omit [Fintype α] in
theorem reduced : Apart (rem u v) (rem v u) := by
  intro i
  rcases le_total (u i) (v i) with h|h
  · exact .inl (sub_eq_zero.mpr (min_eq_left h).symm)
  exact .inr (sub_eq_zero.mpr (min_eq_left h).symm)

theorem total_rem (h : total u = total v) : total (rem u v) = total (rem v u) := by
  unfold total rem at *
  rw [Finset.sum_sub_distrib,Finset.sum_sub_distrib,h]
  congr 1
  exact Finset.sum_congr rfl (fun _ _ => min_comm _ _)

theorem place_rem (p : α → Point) (u v : α → ℝ) :
    place p (rem u v) - place p (rem v u) = place p u - place p v := by
  unfold place
  rw [← Finset.sum_sub_distrib,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [rem,rem,min_comm (v i),sub_smul,sub_smul]
  abel

theorem place_movement (p q : α → Point) (u : α → ℝ) :
    place (q-p) u = place q u - place p u := by
  simp only [place, Pi.sub_apply, smul_sub, Finset.sum_sub_distrib]

theorem place_limit (h : Allowed K u) (a : ∀ i, ‖p i‖ ≤ d) :
    ‖place p u‖ ≤ d * total u := by
  rw [mul_comm,total,Finset.sum_mul]
  refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum ?_)
  intro i _
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (h.pos i)]
  exact mul_le_mul_of_nonneg_left (a i) (h.pos i)

#print axioms place_limit
#print axioms total_rem
#print axioms place_rem
end TriangleTree.Deform
