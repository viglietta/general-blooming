import SolverBoxBoundary

namespace Bridge.Workspace.BoxBoundary
open Extremum LeanCanny.ETR Finset FiniteDrawing.FiniteZero.Thom
open Rewrite (digits)
noncomputable section

def Vanishes {n : ℕ} (P : Set (Fin n → ℝ)) (M : ℕ) (c : ℕ → ℤ) : Prop :=
  ∀ p ∈ frontier P, (∑ u ∈ range ((M+1)^n), (c u : ℝ) *
    Polar.mon n (Formula.extend p) (digits M u)) = 0

def rows (k M : ℕ) (c : ℕ → ℤ) (u b : ℕ) := c (b*(M+1)^(k+1)+u)

def cube (k M : ℕ) (c : ℕ → ℤ) (u b i : ℕ) :=
  c (i*(M+1)^(k+2)+(b*(M+1)^(k+1)+u))

theorem expand_top (k M : ℕ) (c : ℕ → ℝ) (S T : ℕ → ℝ) (v : ℝ)
    (low : ∀ j < k, S j = T j) (high : S k = v) :
    expand (k+1) M c S =
      expand k M (fun u => value M (fun b => c (b*(M+1)^k+u)) v) T := by
  rw [expand,pow_succ',Grid.sum_blocks,sum_comm,expand]
  refine sum_congr rfl fun u hu => ?_
  rw [value,sum_mul]
  refine sum_congr rfl fun b hb => ?_
  have split := Grid.prod_block (M+1) k b u (mem_range.mp hb) (mem_range.mp hu)
    (fun j i => S j ^ i)
  rw [high] at split
  have eq : (∏ j ∈ range k, S j ^ digits M u j) =
      ∏ j ∈ range k, T j ^ digits M u j := by
    refine prod_congr rfl fun j hj => ?_
    rw [low j (mem_range.mp hj)]
  unfold digits at eq ⊢
  rw [split,eq,mul_assoc,mul_comm (v^b)]

variable {k M : ℕ} {c : ℕ → ℤ} {h : (Fin k → ℝ) → ℝ}

theorem law {P : Set (Fin (k+2) → ℝ)} {K : Set (Fin k → ℝ)}
    (spec : Realizes P K h) (van : Vanishes P M c) :
    Both K h M M (fun u b => (rows k M c u b : ℝ)) := by
  apply both_of_frontier (point_cont k) spec
  intro T v fr
  have top := expand_top (k+1) M (fun u => (c u : ℝ)) (Formula.extend (point k T v))
    T v (point_low T v) (by simp [Formula.extend,point])
  exact top.symm.trans (van _ fr)

theorem family_law {P : Set (Fin (k+3) → ℝ)} {K : ℝ → Set (Fin k → ℝ)}
    (spec : RealizesFamily P K h) (van : Vanishes P M c) :
    ∀ t, Both (K t) h M M (atParameter M (fun u b i => (cube k M c u b i : ℝ)) t) := by
  intro t
  apply both_of_frontier (slice_cont k t) (spec t)
  intro T v fr
  let S := Formula.extend (slice k t T v)
  have top := expand_top (k+2) M (fun u => (c u : ℝ)) S S t (fun _ _ => rfl)
    (by simp [S,Formula.extend,slice])
  have mid := expand_top (k+1) M
    (fun u => value M (fun i => (c (i*(M+1)^(k+2)+u) : ℝ)) t)
    S T v (slice_low t T v) (by simp [S,Formula.extend,slice])
  exact (top.trans mid).symm.trans (van _ fr)

private theorem split_digit {n M j : ℕ} (hj : j < (M+1)^(n+1)) :
    ∃ u < (M+1)^n, ∃ b ≤ M, b*(M+1)^n+u = j := by
  rw [pow_succ'] at hj
  have h := pow_pos (Nat.succ_pos M) n
  exact ⟨j%(M+1)^n,Nat.mod_lt _ h,j/(M+1)^n,
    Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul h).mpr hj),Nat.div_add_mod' _ _⟩

theorem rows_nonzero (ne : ∃ j < (M+1)^(k+2), c j ≠ 0) :
    ∃ u < (M+1)^(k+1), ∃ b ≤ M, rows k M c u b ≠ 0 := by
  obtain ⟨j,hj,nz⟩ := ne
  obtain ⟨u,hu,b,hb,rfl⟩ := split_digit hj
  exact ⟨u,hu,b,hb,nz⟩

theorem nonzero (ne : ∃ j < (M+1)^(k+2), c j ≠ 0) :
    Nonzero k M M (fun u b => (rows k M c u b : ℝ)) := by
  obtain ⟨u,hu,b,hb,nz⟩ := rows_nonzero ne
  exact ⟨u,hu,b,hb,Int.cast_ne_zero.mpr nz⟩

theorem cube_nonzero (ne : ∃ j < (M+1)^(k+3), c j ≠ 0) :
    ∃ u < (M+1)^(k+1), ∃ b ≤ M, ∃ i ≤ M, cube k M c u b i ≠ 0 := by
  obtain ⟨j,hj,nz⟩ := ne
  obtain ⟨l,hl,i,hi,rfl⟩ := split_digit hj
  obtain ⟨u,hu,b,hb,rfl⟩ := split_digit hl
  exact ⟨u,hu,b,hb,i,hi,nz⟩

theorem family_nonzero (ne : ∃ j < (M+1)^(k+3), c j ≠ 0) :
    ∃ u < (M+1)^(k+1), ∃ b ≤ M, ∃ i ≤ M, (cube k M c u b i : ℝ) ≠ 0 := by
  obtain ⟨u,hu,b,hb,i,hi,nz⟩ := cube_nonzero ne
  exact ⟨u,hu,b,hb,i,hi,Int.cast_ne_zero.mpr nz⟩

theorem nonzero_slices (ne : ∃ j < (M+1)^(k+3), c j ≠ 0) :
    ∃ E : Set ℝ, E.Finite ∧ E.ncard ≤ M ∧ ∀ t ∉ E,
      Nonzero k M M (atParameter M (fun u b i => (cube k M c u b i : ℝ)) t) := by
  obtain ⟨u,hu,b,hb,nz⟩ := family_nonzero ne
  obtain ⟨fin,card⟩ := root_count (d := M) (f := fun i => (cube k M c u b i : ℝ)) nz
  exact ⟨_,fin,card,fun _ ht => ⟨u,hu,b,hb,ht⟩⟩

#print axioms nonzero_slices
#print axioms law
#print axioms family_law
#print axioms nonzero
#print axioms family_nonzero
end
end Bridge.Workspace.BoxBoundary
