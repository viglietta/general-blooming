import SolverExtremumFamily
import SolverTensorAddress

namespace Bridge.Workspace.BoxBoundary
open Filter Topology Set Metric Extremum LeanCanny.ETR
noncomputable section

def point (k : ℕ) (T : ℕ → ℝ) (v : ℝ) (i : Fin (k+2)) : ℝ :=
  if i.val = k+1 then v else T i.val

def slice (k : ℕ) (t : ℝ) (T : ℕ → ℝ) (v : ℝ) (i : Fin (k+3)) : ℝ :=
  if i.val = k+2 then t else if i.val = k+1 then v else T i.val

variable {k : ℕ}

def Realizes (P : Set (Fin (k+2) → ℝ)) (K : Set (Fin k → ℝ)) (h : (Fin k → ℝ) → ℝ) :=
  ∀ T v, point k T v ∈ P ↔ ∃ x ∈ box K T, h x = v

def RealizesFamily (P : Set (Fin (k+3) → ℝ)) (K : ℝ → Set (Fin k → ℝ))
    (h : (Fin k → ℝ) → ℝ) :=
  ∀ t T v, slice k t T v ∈ P ↔ ∃ x ∈ box (K t) T, h x = v

def region (K : Set (Fin k → ℝ)) (h : (Fin k → ℝ) → ℝ) : Set (Fin (k+2) → ℝ) :=
  {p | ∃ x ∈ box K (Formula.extend p), h x = p ⟨k+1,by omega⟩}

def familyRegion (K : ℝ → Set (Fin k → ℝ)) (h : (Fin k → ℝ) → ℝ) : Set (Fin (k+3) → ℝ) :=
  {p | ∃ x ∈ box (K (p ⟨k+2,by omega⟩)) (Formula.extend p), h x = p ⟨k+1,by omega⟩}

theorem box_eq (K : Set (Fin k → ℝ)) {S T : ℕ → ℝ} (same : ∀ j < k+1, S j = T j) :
    box K S = box K T := by
  have c : center k S = center k T := funext fun i => same (i.val+1) (Nat.succ_lt_succ i.isLt)
  rw [box,box,c,same 0 (Nat.succ_pos _)]

theorem point_low (T : ℕ → ℝ) (v : ℝ) : ∀ j < k+1, Formula.extend (point k T v) j = T j := by
  intro j hj
  simp [Formula.extend,point,show j < k+2 by omega,hj.ne]

theorem slice_low (t : ℝ) (T : ℕ → ℝ) (v : ℝ) :
    ∀ j < k+1, Formula.extend (slice k t T v) j = T j := by
  intro j hj
  simp [Formula.extend,slice,show j < k+3 by omega,show j ≠ k+2 by omega,hj.ne]

theorem realizes_region (K : Set (Fin k → ℝ)) (h : (Fin k → ℝ) → ℝ) :
    Realizes (region K h) K h := by
  intro T v
  rw [region,mem_ofPred_eq,box_eq K (point_low T v)]
  simp [point]

theorem realizes_family (K : ℝ → Set (Fin k → ℝ)) (h : (Fin k → ℝ) → ℝ) :
    RealizesFamily (familyRegion K h) K h := by
  intro t T v
  rw [familyRegion,mem_ofPred_eq,box_eq _ (slice_low t T v)]
  simp [slice]

theorem point_cont (k : ℕ) (T : ℕ → ℝ) : Continuous (point k T) := by
  apply continuous_pi
  intro i
  by_cases h : i.val = k+1
  · simp only [point,h,ite_eq_left]
    exact continuous_id
  · simpa [point,h] using (continuous_const : Continuous (fun _ : ℝ => T i.val))

theorem slice_cont (k : ℕ) (t : ℝ) (T : ℕ → ℝ) : Continuous (slice k t T) := by
  apply continuous_pi
  intro i
  by_cases h : i.val = k+2
  · simpa [slice,h] using (continuous_const : Continuous (fun _ : ℝ => t))
  by_cases g : i.val = k+1
  · simp [slice,g]
    exact continuous_id
  · simpa [slice,h,g] using (continuous_const : Continuous (fun _ : ℝ => T i.val))

theorem extreme_frontier {X Y : Type} [TopologicalSpace Y]
    {curve : ℝ → Y} {P : Set Y} {A : Set X} {h : X → ℝ}
    (cont : Continuous curve) (spec : ∀ v, curve v ∈ P ↔ ∃ x ∈ A, h x = v)
    {x : X} (hx : x ∈ A)
    (best : (∀ y ∈ A, h x ≤ h y) ∨ (∀ y ∈ A, h x ≥ h y)) :
    curve (h x) ∈ frontier P := by
  refine ⟨subset_closure ((spec _).mpr ⟨x,hx,rfl⟩),?_⟩
  intro inside
  have near : curve ⁻¹' P ∈ 𝓝 (h x) := cont.continuousAt (mem_interior_iff_mem_nhds.mp inside)
  obtain ⟨r,hr,sub⟩ := Metric.mem_nhds_iff.mp near
  rcases best with lo|hi
  · have hit : h x-r/2 ∈ Metric.ball (h x) r := by
      rw [Metric.mem_ball,Real.dist_eq,show h x-r/2-h x = -(r/2) by ring,abs_neg,
        abs_of_pos (half_pos hr)]
      exact half_lt_self hr
    obtain ⟨y,hy,e⟩ := (spec _).mp (sub hit)
    exact (sub_lt_self _ (half_pos hr)).not_ge ((lo y hy).trans_eq e)
  · have hit : h x+r/2 ∈ Metric.ball (h x) r := by
      rw [Metric.mem_ball,Real.dist_eq,add_sub_cancel_left,abs_of_pos (half_pos hr)]
      exact half_lt_self hr
    obtain ⟨y,hy,e⟩ := (spec _).mp (sub hit)
    exact (lt_add_of_pos_right _ (half_pos hr)).not_ge (e.symm.trans_le (hi y hy))

theorem both_of_frontier {Y : Type} [TopologicalSpace Y] {P : Set Y}
    {curve : (ℕ → ℝ) → ℝ → Y} {K : Set (Fin k → ℝ)} {h : (Fin k → ℝ) → ℝ}
    {M N : ℕ} {c : Rows} (cont : ∀ T, Continuous (curve T))
    (spec : ∀ T v, curve T v ∈ P ↔ ∃ x ∈ box K T, h x = v)
    (zero : ∀ T v, curve T v ∈ frontier P → equation k M N c T v = 0) :
    Both K h M N c := by
  constructor
  · exact fun T _ _ hx best => zero T _ (extreme_frontier (cont T) (spec T) hx (.inl best))
  · exact fun T _ _ hx best => zero T _ (extreme_frontier (cont T) (spec T) hx (.inr best))

#print axioms realizes_region
#print axioms realizes_family
#print axioms both_of_frontier
end
end Bridge.Workspace.BoxBoundary
