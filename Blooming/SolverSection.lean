import SolverStratum
import SolverAccess

namespace FiniteDrawing.Signs
open LeanCanny.ETR Set

variable (n : ℕ) (f : Formula)
noncomputable def box (x : Fin n → ℝ) (r : ℝ) (w : Lifted n f × (Fin n → ℝ)) :=
  ((equation n (tests f)).eval (env n f w.1))^2 +
    ∑ i, (r^2 - (w.1.1 i - x i)^2 - (w.2 i)^2)^2

def LocalFinite : Prop := ∀ (x : Fin n → ℝ) (r : ℝ), 0 < r →
  Few {w | box n f x r w = 0}

theorem section_few (h : LocalFinite n f) (x : Fin n → ℝ) (r : ℝ) (hr : 0 < r) :
    Few (sectionAt (surface n f) Prod.fst x r) := by
  have q := few_inequalities
    (fun z => (equation n (tests f)).eval (env n f z))
    (fun i (z : Lifted n f) => r^2 - (z.1 i - x i)^2) (h x r hr)
  have e : sectionAt (surface n f) Prod.fst x r =
      {z | (equation n (tests f)).eval (env n f z) = 0 ∧
        ∀ i, 0 ≤ r^2 - (z.1 i - x i)^2} := by
    ext z
    simp only [sectionAt,surface,mem_inter_iff,mem_ofPred_eq,mem_preimage,
      Metric.mem_closedBall,dist_pi_le_iff hr.le,Real.dist_eq]
    refine and_congr_right fun _ => forall_congr' fun i => ?_
    rw [sub_nonneg,← sq_le_sq₀ (abs_nonneg _) hr.le,sq_abs]
  rw [e]
  exact q

noncomputable def shadow (x : Fin n → ℝ) : Set (Fin n → ℝ) :=
  Prod.fst '' pathComponentIn (surface n f) (lift n f x)
def accepted := {x : Fin n → ℝ | f.Holds (Formula.extend x)}
variable {n f}
theorem self_mem (h : f.arity ≤ n) (x) : x ∈ shadow n f x :=
  ⟨lift n f x,mem_pathComponentIn_self (lift_mem h x),rfl⟩

theorem in_shadow (h : f.arity ≤ n) (x y) :
    y ∈ shadow n f x ↔ JoinedIn (stratum f x) x y := by
  rw [← stratum_iff f x h]
  constructor
  · rintro ⟨z,hz,rfl⟩
    rwa [unique h (pathComponentIn_subset hz)]
  exact fun a => ⟨lift n f y,a,rfl⟩

theorem shadow_allowed (h : f.arity ≤ n) {x} (a : x ∈ accepted n f) :
    shadow n f x ⊆ accepted n f := by
  intro y hy
  exact allowed f x a ((in_shadow h x y).mp hy).target_mem

theorem approach (h : f.arity ≤ n) (finite : LocalFinite n f)
    {x y} (a : x ∈ accepted n f) (b : y ∈ accepted n f) (e : y ∈ closure (shadow n f x)) :
    JoinedIn (accepted n f) x y := by
  have u := access continuous_fst (section_few n f finite y) e
  exact u.mono (insert_subset b (shadow_allowed h a))

#print axioms section_few
#print axioms in_shadow
#print axioms approach
end FiniteDrawing.Signs
