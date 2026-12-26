import SolverBoxed

namespace Bridge.Workspace.Extremum
open Filter Topology Set Metric
noncomputable section

variable {X P : Type} [MetricSpace X] [TopologicalSpace P]

theorem stable {K : Set X} {x : X} (hx : x ∈ K) {Q : X → Prop}
    (h : ∀ᶠ y in 𝓝[K] x, Q y)
    (c : P → X) (r : P → ℝ) (hc : Continuous c) (hr : Continuous r)
    (hit : ∀ z : X, ∀ δ : ℝ, 0 < δ → ∃ A, c A = z ∧ r A = δ) :
    ∃ A : P, ∀ᶠ T in 𝓝 A, 0 < r T ∧ x ∈ K ∩ closedBall (c T) (r T) ∧
      ∀ y ∈ K ∩ closedBall (c T) (r T), Q y := by
  obtain ⟨δ,pos,sub⟩ := Metric.mem_nhdsWithin_iff.mp h
  obtain ⟨A,eq,rad⟩ := hit x (δ/2) (half_pos pos)
  have inside : ∀ᶠ T in 𝓝 A, dist x (c T) < r T := by
    apply (isOpen_lt (continuous_const.dist hc) hr).mem_nhds
    simp only [mem_ofPred_eq,eq,rad,dist_self]
    exact half_pos pos
  have near : ∀ᶠ T in 𝓝 A, r T + dist (c T) x < δ := by
    apply (isOpen_lt (hr.add (hc.dist continuous_const)) continuous_const).mem_nhds
    simp only [mem_ofPred_eq,Pi.add_apply,eq,rad,dist_self,add_zero]
    exact half_lt_self pos
  refine ⟨A,?_⟩
  filter_upwards [inside,near] with T a b
  refine ⟨dist_nonneg.trans_lt a,⟨hx,mem_closedBall.mpr a.le⟩,?_⟩
  intro y hy
  have lt := (dist_triangle y (c T) x).trans_lt
    ((add_le_add_left (mem_closedBall.mp hy.2) _).trans_lt b)
  exact sub ⟨mem_ball.mpr lt,hy.1⟩

def center (k : ℕ) (T : ℕ → ℝ) (i : Fin k) := T (i.val+1)

theorem center_continuous (k : ℕ) : Continuous (center k) :=
  continuous_pi fun i => continuous_apply (i.val+1)

theorem center_radius (k : ℕ) (x : Fin k → ℝ) (r : ℝ) :
    ∃ T : ℕ → ℝ, center k T = x ∧ T 0 = r := by
  let T (n : ℕ) := if n = 0 then r else if h : n-1 < k then x ⟨n-1,h⟩ else 0
  refine ⟨T,?_,by simp [T]⟩
  funext i
  simp [center,T]

def box {k : ℕ} (K : Set (Fin k → ℝ)) (T : ℕ → ℝ) :=
  K ∩ closedBall (center k T) (T 0)

theorem stable_box {k : ℕ} {K : Set (Fin k → ℝ)} {x : Fin k → ℝ}
    (hx : x ∈ K) {Q : (Fin k → ℝ) → Prop} (h : ∀ᶠ y in 𝓝[K] x, Q y) :
    ∃ A : ℕ → ℝ, ∀ᶠ T in 𝓝 A, 0 < T 0 ∧ x ∈ box K T ∧ ∀ y ∈ box K T, Q y :=
  stable hx h (center k) (fun T => T 0) (center_continuous k) (continuous_apply 0)
    (fun z δ _ => center_radius k z δ)

#print axioms stable_box

end
end Bridge.Workspace.Extremum
