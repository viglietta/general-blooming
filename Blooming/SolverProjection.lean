import SolverGram
import SolverWalk

namespace Bridge.Workspace.Walk

def projection (m : ℕ) (B : ℕ → ℕ → ℤ) (d : ℕ → ℤ) (r i j : ℕ) :=
  ∑ l ∈ Finset.range (r+1), d l * pow m B (r-l) i j

theorem projection_shift (m : ℕ) (B : ℕ → ℕ → ℤ) (d : ℕ → ℤ) (r n : ℕ)
    (hr : r ≤ n) (high : ∀ l, r < l → l ≤ n → d l = 0)
    (i j : ℕ) (hj : j < 2^m) :
    mul m (pow m B (n-r)) (projection m B d r) i j = projection m B d n i j := by
  unfold mul projection
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Eq.trans ?_ (Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hr)) ?_)
  · apply Finset.sum_congr rfl
    intro l hl
    have := Finset.mem_range.mp hl
    rw [show n-l = n-r+(r-l) by omega,pow_add m B _ _ _ _ hj]
    unfold mul
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun t _ => mul_left_comm _ _ _
  · intro l hl hn
    rw [Finset.mem_range] at hl hn
    rw [high l (by omega) (by omega),zero_mul]

theorem projection_kernel (m rows : ℕ) (A : ℕ → ℕ → ℤ) (d : ℕ → ℤ) (r : ℕ)
    (h : ∀ i < 2^m, ∀ j < 2^m, projection m (gram rows A) d (2^m) i j = 0)
    (hr : r ≤ 2^m) (high : ∀ l, r < l → l ≤ 2^m → d l = 0)
    (j : ℕ) (hj : j < 2^m) :
    ∀ i < rows, act m A (fun t => projection m (gram rows A) d r t j) i = 0 := by
  apply gram_power m rows A _ (2^m-r)
  intro i hi
  exact (projection_shift m (gram rows A) d r _ hr high i j hj).trans (h i hi j hj)

theorem projection_act (m rows : ℕ) (A : ℕ → ℕ → ℤ) (d : ℕ → ℤ) (r : ℕ)
    (v : ℕ → ℤ) (hv : ∀ i < rows, act m A v i = 0) (i : ℕ) (hi : i < 2^m) :
    act m (projection m (gram rows A) d r) v i = d r * v i := by
  have expand : act m (projection m (gram rows A) d r) v i =
      ∑ l ∈ Finset.range (r+1), d l * act m (pow m (gram rows A) (r-l)) v i := by
    simp only [act,projection,Finset.sum_mul,Finset.mul_sum,Int.mul_assoc]
    rw [Finset.sum_comm]
  rw [expand,Finset.sum_range_succ,Finset.sum_eq_zero,zero_add]
  · simp [pow,act,ite_mul,hi]
  · intro l hl
    have := Finset.mem_range.mp hl
    rw [show r-l = r-l-1+1 by omega,
      (gram_power_iff m rows A v (r-l-1)).mpr hv i hi,mul_zero]

theorem projection_nonzero (m rows : ℕ) (A : ℕ → ℕ → ℤ) (d : ℕ → ℤ) (r : ℕ)
    (v : ℕ → ℤ) (hv : ∀ i < rows, act m A v i = 0) (i : ℕ) (hi : i < 2^m)
    (hd : d r ≠ 0) (hne : v i ≠ 0) :
    ∃ j < 2^m, projection m (gram rows A) d r i j ≠ 0 := by
  by_contra! h
  apply mul_ne_zero hd hne
  rw [← projection_act m rows A d r v hv i hi]
  exact Finset.sum_eq_zero fun j hj => by rw [h j (Finset.mem_range.mp hj),zero_mul]

#print axioms projection_kernel
#print axioms projection_act
#print axioms projection_nonzero

end Bridge.Workspace.Walk
