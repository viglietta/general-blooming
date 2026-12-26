import SolverCoercive
import SolverZeroAccess
import SolverAccum

namespace FiniteDrawing.FiniteZero
open Filter Topology Set
variable {ι : Type} [Fintype ι] {d : ℕ} {F : (ι → ℝ) → ℝ}

theorem perturb_le (hf : Degree d F) (pos : ∀ z, 0 ≤ F z) (x : ι → ℝ) (hx : F x = 0) :
    ∃ y ∈ pathComponentIn {z | F z = 0} x, penalty d y ≤ penalty d x ∧
      ((0 : ℝ),y) ∈ closure {p : ℝ × (ι → ℝ) | 0 < p.1 ∧
        ∀ᶠ z in 𝓝 p.2, F p.2 + p.1 * penalty d p.2 ≤ F z + p.1 * penalty d z} := by
  let S := {z | F z = 0}
  let C := pathComponentIn S x
  have hxC : x ∈ C := mem_pathComponentIn_self hx
  obtain ⟨U,op,inside,avoid⟩ := normal_exists_closure_subset
    (zero_path_closed hf x) (zero_path_diff_closed hf x).isOpen_compl
    (fun _ h bad => bad.2 h)
  let K := {z | penalty d z ≤ penalty d x + 1} ∩ closure U
  have comp : IsCompact K := (penalty_compact d _).inter_right isClosed_closure
  have lt : penalty d x < penalty d x + 1 := lt_add_one _
  have hxK : x ∈ K := ⟨lt.le,subset_closure (inside hxC)⟩
  obtain ⟨y,hy,zy,pay,lim⟩ := accumulated comp hf.continuous (penalty_cont d)
    pos (penalty_nonneg d) hxK hx
  have hyC : y ∈ C := by
    by_contra bad
    exact avoid hy.2 ⟨zy,bad⟩
  have hyI : y ∈ interior K := by
    rw [mem_interior_iff_mem_nhds]
    exact inter_mem ((penalty_cont d).continuousAt (Iic_mem_nhds (pay.trans_lt lt)))
      (mem_of_superset (op.mem_nhds (inside hyC)) subset_closure)
  refine ⟨y,hyC,pay,?_⟩
  have openK : IsOpen {p : ℝ × (ι → ℝ) | p.2 ∈ interior K} :=
    isOpen_interior.preimage continuous_snd
  refine closure_mono ?_ (openK.inter_closure ⟨hyI,lim⟩)
  rintro p ⟨hp,ht,_,least⟩
  refine ⟨ht,?_⟩
  exact mem_of_superset (mem_interior_iff_mem_nhds.mp hp) (fun z hz => least z hz)

theorem perturb (hf : Degree d F) (pos : ∀ z, 0 ≤ F z) (x : ι → ℝ) (hx : F x = 0) :
    ∃ y ∈ pathComponentIn {z | F z = 0} x,
      ((0 : ℝ),y) ∈ closure {p : ℝ × (ι → ℝ) | 0 < p.1 ∧
        ∀ᶠ z in 𝓝 p.2, F p.2 + p.1 * penalty d p.2 ≤ F z + p.1 * penalty d z} := by
  obtain ⟨y,hy,_,lim⟩ := perturb_le hf pos x hx
  exact ⟨y,hy,lim⟩

theorem perturb_min (hf : Degree d F) (pos : ∀ z, 0 ≤ F z) (x : ι → ℝ) (hx : F x = 0) :
    ∃ y ∈ pathComponentIn {z | F z = 0} x,
      (∀ z ∈ pathComponentIn {z | F z = 0} x, penalty d y ≤ penalty d z) ∧
      ((0 : ℝ),y) ∈ closure {p : ℝ × (ι → ℝ) | 0 < p.1 ∧
        ∀ᶠ z in 𝓝 p.2, F p.2 + p.1 * penalty d p.2 ≤ F z + p.1 * penalty d z} := by
  obtain ⟨v,hv,least⟩ := penalty_min d (zero_path_closed hf x)
    ⟨x,mem_pathComponentIn_self hx⟩
  obtain ⟨y,hy,le,lim⟩ := perturb_le hf pos v hv.target_mem
  exact ⟨y,hv.trans hy,fun z hz => le.trans (least z hz),lim⟩

#print axioms perturb
#print axioms perturb_min
end FiniteDrawing.FiniteZero
