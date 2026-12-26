import SolverSpineBranch
import SolverSpineMoving

noncomputable section
namespace TriangleTree.Book.Spine

theorem strict {c d k : ℝ} (hk : 1 < k) (unit : c^2 + d^2 = 1)
    (l : 0 ≤ k * d) (u : k * d ≤ 1) (h : 0 ≤ c) : 0 < c := by
  have p : 0 < k := one_pos.trans hk
  have q : 0 ≤ d := nonneg_of_mul_nonneg_right l p
  have r : d < 1 := (mul_lt_mul_iff_right₀ p).mp (by rw [mul_one]; exact u.trans_lt hk)
  apply lt_of_le_of_ne h
  intro eq
  rw [← eq] at unit
  nlinarith only [q,r,unit]

variable {ι U : Type} [TopologicalSpace U] {F : U → ι → Face} {i j : ι}

theorem branch {k : ℝ} (hk : 1 < k)
    (a : Moving fun x => F x i) (b : Moving fun x => F x j)
    (h : ∀ x, Hinge (F x) i j) :
    Branch F (fun x => k * sine (F x i) (F x j))
      (fun x => cosine (F x i) (F x j)) := by
  refine ⟨continuous_const.mul (a.sin_cont b), a.cos_cont b, ?_, ?_⟩
  · exact fun x => strict hk ((h x).unit (a.pos x) (b.pos x))
  · intro x c e
    exact (h x).at_zero (a.pos x) (b.pos x) c
      ((mul_eq_zero.mp e).resolve_left (one_pos.trans hk).ne')

theorem branch_scaled {a T S : ℝ} (p : 0 < S) (e : S < a*T)
    (r : Moving fun x => F x i) (l : Moving fun x => F x j)
    (h : ∀ x, Hinge (F x) i j) :
    Branch F (fun x => a*T * sine (F x i) (F x j) / S)
      (fun x => cosine (F x i) (F x j)) := by
  have k : 1 < a*T/S := (one_lt_div p).mpr e
  have g := branch k r l h
  have eq : (fun x => a*T * sine (F x i) (F x j) / S) =
      (fun x => a*T/S * sine (F x i) (F x j)) := by
    funext x
    ring
  rw [eq]
  exact g

end TriangleTree.Book.Spine
