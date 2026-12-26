import SolverPolarDefs
import SolverGridMono
import SolverMoments

namespace Bridge.Workspace.Polar
open Finset Rewrite
open FiniteDrawing.FiniteZero Thom
noncomputable section

open Radix Grid

theorem moment_exists (D : ℕ) : ∃ w, Moments D w := by
  have one (r : ℕ) : ∃ a : ℕ → ℤ, a (D+1) ≠ 0 ∧ ∀ p ≤ D,
      (∑ u ∈ range (D+1), (u : ℤ)^p * a u) = if p = r then a (D+1) else 0 := by
    let s : Unit → Complexity.Word := fun _ => []
    obtain ⟨a,_,h⟩ := weights (Short.const s D) (Short.const s r)
    exact ⟨a (),h ()⟩
  choose w h using one
  exact ⟨w,h⟩

theorem box_extract (k D : ℕ) (w : Table) (hw : Moments D w)
    (p : ℕ → ℕ) (h : ∀ i < k, p i < D+1) (v : ℕ) (hv : v < (D+1)^k) :
    (∑ u ∈ range ((D+1)^k), (∏ j ∈ range k, grid D u j ^ p j) *
      (kernel k D w v u : ℝ)) =
      if v = pack (D+1) k p then (scale D w : ℝ)^k else 0 := by
  let f (j u : ℕ) := (u : ℝ)^p j * (coeff D w (digits D v j) u : ℝ)
  refine Eq.trans ?_ ((sum_grid (D+1) k f).trans ?_)
  · apply sum_congr rfl
    intro u _
    rw [kernel,Int.cast_prod,← prod_mul_distrib]
    rfl
  · rw [← grid_delta k D p h _ v hv]
    apply prod_congr rfl
    intro j hj
    have hr : digits D v j ≤ D := Nat.le_of_lt_succ (Nat.mod_lt _ (Nat.succ_pos _))
    exact coeff_moment hw hr (Nat.le_of_lt_succ (h j (mem_range.mp hj)))

theorem row_nonzero (k M : ℕ) (c : Table) (b u : ℕ) (hu : u < (M+1)^k) (ne : c u b ≠ 0) :
    ∃ T : ℕ → ℝ, row k M c T b ≠ 0 := by
  obtain ⟨w,hw⟩ := moment_exists M
  by_contra! zero
  have a : (∑ v ∈ range ((M+1)^k), row k M c (grid M v) b * (kernel k M w u v : ℝ)) = 0 :=
    sum_eq_zero fun v _ => by rw [zero,zero_mul]
  simp only [row,sum_mul,mul_assoc] at a
  rw [sum_comm] at a
  have each (j : ℕ) (hj : j ∈ range ((M+1)^k)) :
      (∑ v ∈ range ((M+1)^k), (c j b : ℝ) * ((∏ l ∈ range k, grid M v l ^ digits M j l) *
        (kernel k M w u v : ℝ))) =
        (c j b : ℝ) * (if u = j then (scale M w : ℝ)^k else 0) := by
    rw [← mul_sum,box_extract k M w hw (digits M j) (fun _ _ => Nat.mod_lt _ (Nat.succ_pos _)) u hu]
    rw [show pack (M+1) k (digits M j) = j from pack_get _ _ _ (Nat.succ_pos _) (mem_range.mp hj)]
  rw [sum_congr rfl each,sum_eq_single_of_mem _ (mem_range.mpr hu)] at a
  · rw [ite_eq_left rfl] at a
    exact mul_ne_zero (Int.cast_ne_zero.mpr ne) (pow_ne_zero k (scale_real_pos hw).ne') a
  · intro j _ hj
    rw [ite_eq_right (Ne.symm hj),mul_zero]

def Interpolates (k D : ℕ) (F : (ℕ → ℝ) → ℝ) : Prop :=
  ∀ w : Table, Moments D w → ∀ T : ℕ → ℝ,
    (∑ v ∈ range ((D+1)^k), (∑ u ∈ range ((D+1)^k), F (grid D u) * (kernel k D w v u : ℝ)) *
      ∏ j ∈ range k, T j ^ digits D v j) = (scale D w : ℝ)^k * F T

variable {k D : ℕ} {F : (ℕ → ℝ) → ℝ}
theorem Interpolates.mono (p : ℕ → ℕ) (h : ∀ i < k, p i < D+1) :
    Interpolates k D (fun T => ∏ j ∈ range k, T j ^ p j) := by
  intro w hw T
  have ht := pack_lt (D+1) k p (Nat.succ_pos _) h
  rw [sum_eq_single_of_mem _ (mem_range.mpr ht)]
  · rw [box_extract k D w hw p h _ ht,ite_eq_left rfl]
    apply congrArg ((scale D w : ℝ)^k * ·)
    apply prod_congr rfl
    intro j hj
    exact congrArg (T j ^ ·) (get_pack _ _ _ (Nat.succ_pos _) h _ (mem_range.mp hj))
  · intro v hv ne
    rw [box_extract k D w hw p h _ (mem_range.mp hv),ite_eq_right ne,zero_mul]

theorem Interpolates.smul (a : ℝ) (h : Interpolates k D F) :
    Interpolates k D (fun T => a * F T) := by
  intro w hw T
  simp only [mul_assoc,← mul_sum]
  rw [h w hw T,mul_left_comm]

theorem Interpolates.sum (n : ℕ) (f : ℕ → (ℕ → ℝ) → ℝ)
    (h : ∀ i < n, Interpolates k D (f i)) :
    Interpolates k D (fun T => ∑ i ∈ range n, f i T) := by
  intro w hw T
  simp only [sum_mul]
  rw [mul_sum]
  calc
    _ = ∑ v ∈ range ((D+1)^k), ∑ i ∈ range n, (∑ u ∈ range ((D+1)^k),
        f i (grid D u) * (kernel k D w v u : ℝ)) * ∏ j ∈ range k, T j ^ digits D v j := by
      apply sum_congr rfl
      intro v _
      rw [sum_comm]
      simp only [sum_mul]
    _ = _ := by
      rw [sum_comm]
      exact sum_congr rfl fun i hi => h i (mem_range.mp hi) w hw T

theorem Interpolates.zero (h : Interpolates k D F)
    (hz : ∀ u < (D+1)^k, F (grid D u) = 0) (T : ℕ → ℝ) : F T = 0 := by
  obtain ⟨w,hw⟩ := moment_exists D
  apply (mul_eq_zero.mp _).resolve_left (pow_ne_zero k (scale_real_pos hw).ne')
  rw [← h w hw T]
  apply sum_eq_zero
  intro v _
  rw [sum_eq_zero,zero_mul]
  exact fun u hu => by rw [hz u (mem_range.mp hu),zero_mul]

theorem Interpolates.mono_dot (p : ℕ → ℕ) (x : ℕ → ℝ) (b : ℕ)
    (h : ∀ i < k, p i + b ≤ D) :
    Interpolates k D (fun T => (∏ j ∈ range k, T j ^ p j) * dot k T x ^ b) := by
  induction b generalizing p with
  | zero =>
    simp only [pow_zero,mul_one]
    exact Interpolates.mono p (fun i hi => Nat.lt_succ_of_le (h i hi))
  | succ b ih =>
    have e (T : ℕ → ℝ) : (∏ j ∈ range k, T j ^ p j) * dot k T x ^ (b+1) =
        ∑ i ∈ range k, x i * ((∏ j ∈ range k, T j ^ (p j + unit i 1 j)) * dot k T x ^ b) := by
      rw [pow_succ,← mul_assoc]
      conv_lhs => rhs; rw [dot]
      rw [mul_sum]
      apply sum_congr rfl
      intro i hi
      have t : (∏ j ∈ range k, T j ^ unit i 1 j) = T i := by
        rw [prod_eq_single_of_mem i hi]
        · simp [unit]
        · intro j _ ne
          simp [unit,ne]
      simp only [pow_add,prod_mul_distrib,t]
      ring
    simp only [e]
    apply Interpolates.sum k (fun i T =>
      x i * ((∏ j ∈ range k, T j ^ (p j + unit i 1 j)) * dot k T x ^ b))
    intro i _
    apply Interpolates.smul
    apply ih (fun j => p j + unit i 1 j)
    intro j hj
    have := h j hj
    unfold unit
    split <;> omega

theorem interpolates_H (k M N : ℕ) (c : Table) (x : ℕ → ℝ) (r : ℕ) :
    Interpolates k (M+N) (fun T => H k M N c r T (dot k T x)) := by
  simp only [H,jet,Thom.value,iterate_diff]
  apply Interpolates.sum (N-r+1) (fun b T => (row k M c T (b+r) *
    ∏ a ∈ range r, ((b+a+1 : ℕ) : ℝ)) * dot k T x ^ b)
  intro b hb
  simp only [row,sum_mul]
  apply Interpolates.sum ((M+1)^k) (fun u T => (c u (b+r) : ℝ) *
    (∏ j ∈ range k, T j ^ digits M u j) * (∏ a ∈ range r, ((b+a+1 : ℕ) : ℝ)) * dot k T x ^ b)
  intro u _
  have h : ∀ j < k, digits M u j + b ≤ M+N := by
    intro j _
    have a : digits M u j < M+1 := Nat.mod_lt _ (Nat.succ_pos _)
    omega
  have t := Interpolates.smul ((c u (b+r) : ℝ) * ∏ a ∈ range r, ((b+a+1 : ℕ) : ℝ))
    (Interpolates.mono_dot _ x b h)
  refine Eq.mp (congrArg (Interpolates k (M+N)) ?_) t
  funext T
  ring

#print axioms row_nonzero
#print axioms interpolates_H

end
end Bridge.Workspace.Polar
