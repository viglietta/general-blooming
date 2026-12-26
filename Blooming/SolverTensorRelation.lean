import SolverTensorPower
import SolverTensorSize
import SolverTensor

namespace Bridge.Workspace.Polar
open Finset Rewrite
noncomputable section

def matrix (k d M N m : ℕ) (W : Cube) (a j : ℕ) :=
  Walk.pow m (links k d (M+N) W) (j % (N+1))
    (headCell k d M N (j / (N+1)) % 2^m) (a % 2^m)

def expand (N : ℕ) (A : ℤ) (f : ℕ → ℤ) (u b : ℕ) := f (u*(N+1)+b) * A^b

variable {k d M N m : ℕ} {A : ℤ} {W : Cube} {x : ℕ → ℝ} {f : ℕ → ℤ}

theorem column (hd : 0 < d) (size : cells k d (M+N) ≤ 2^m)
    (ok : Matches k d A W x) (T : ℕ → ℝ) (j : ℕ) :
    (∑ a ∈ range (cells k d (M+N)), (matrix k d M N m W a j : ℝ) * val k d (M+N) T x a) =
      ((A : ℝ)*dot k T x)^(j%(N+1)) * mon k T (digits M (j/(N+1))) := by
  obtain ⟨lt,full,eq⟩ := seed hd k M N (j/(N+1)) T x
  have h : room k d (M+N) (headCell k d M N (j/(N+1))) (j%(N+1)) := by
    intro l hl
    exact (Nat.add_le_add_left (Nat.le_of_lt_succ (Nat.mod_lt _ (Nat.succ_pos _))) _).trans
      (full l hl)
  rw [← eq,← tensor_power hd size ok T lt h]
  refine sum_congr rfl fun a ha => ?_
  rw [matrix,Nat.mod_eq_of_lt (lt.trans_le size),Nat.mod_eq_of_lt ((mem_range.mp ha).trans_le size)]

theorem expand_ne (nz : A ≠ 0) (nonzero : ∃ j < cols k M N, f j ≠ 0) :
    ∃ u < (M+1)^k, ∃ b ≤ N, expand N A f u b ≠ 0 := by
  obtain ⟨j,hj,ne⟩ := nonzero
  have pos := Nat.succ_pos N
  refine ⟨j/(N+1),(Nat.div_lt_iff_lt_mul pos).mpr hj,j%(N+1),
    Nat.le_of_lt_succ (Nat.mod_lt _ pos),?_⟩
  rw [expand,Nat.div_add_mod']
  exact mul_ne_zero ne (pow_ne_zero _ nz)

theorem flatten (k M N : ℕ) (A : ℤ) (f : ℕ → ℤ) (T x : ℕ → ℝ) :
    H k M N (expand N A f) 0 T (dot k T x) =
      ∑ j ∈ range (cols k M N), (f j : ℝ) * (((A : ℝ)*dot k T x)^(j%(N+1)) *
        mon k T (digits M (j/(N+1)))) := by
  change (∑ b ∈ range (N+1), row k M (expand N A f) T b * dot k T x ^ b) = _
  simp only [row,sum_mul,cols]
  rw [sum_comm,Grid.sum_blocks]
  refine sum_congr rfl fun u _ => sum_congr rfl fun b hb => ?_
  have lt := mem_range.mp hb
  rw [Nat.add_comm (u*(N+1)),Nat.add_mul_div_right _ _ (Nat.succ_pos _),
    Nat.div_eq_of_lt lt,zero_add,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt lt]
  rw [expand,Nat.add_comm b,Int.cast_mul,Int.cast_pow]
  unfold mon
  ring

theorem relation (hd : 0 < d) (size : cells k d (M+N) ≤ 2^m)
    (ok : Matches k d A W x)
    (ann : ∀ a < cells k d (M+N), (∑ j ∈ range (cols k M N), matrix k d M N m W a j * f j) = 0)
    (T : ℕ → ℝ) : H k M N (expand N A f) 0 T (dot k T x) = 0 := by
  rw [flatten]
  simp_rw [← column hd size ok T, mul_sum]
  rw [sum_comm]
  refine sum_eq_zero fun a ha => ?_
  have z := congrArg (fun b : ℤ => (b : ℝ) * val k d (M+N) T x a) (ann a (mem_range.mp ha))
  simp only [Int.cast_sum,Int.cast_mul,Int.cast_zero,zero_mul,sum_mul] at z
  refine Eq.trans (sum_congr rfl ?_) z
  intro j _
  ring

#print axioms relation
#print axioms expand_ne
end
end Bridge.Workspace.Polar
