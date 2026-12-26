import SolverWalk

namespace Bridge.Workspace.Walk

def identity (i j : ℕ) : ℤ := if i = j then 1 else 0

def ordered (m : ℕ) (A : ℕ → ℕ → ℕ → ℤ) : ℕ → ℕ → ℕ → ℤ
  | 0 => identity
  | n+1 => mul m (ordered m A n) (A n)

def layer (m k : ℕ) (A : ℕ → ℕ → ℕ → ℤ) (i j : ℕ) : ℤ :=
  if j / 2^m = (i / 2^m + 1) % 2^k then A (i / 2^m) (i % 2^m) (j % 2^m) else 0

def pad (M : ℕ → ℕ → ℤ) (n t : ℕ) := if t < n then M else identity

private theorem blocks (a b : ℕ) (f : ℕ → ℤ) :
    (∑ t ∈ Finset.range (a*b), f t) =
      ∑ h ∈ Finset.range b, ∑ t ∈ Finset.range a, f (a*h + t) := by
  induction b with
  | zero => simp
  | succ b ih => rw [Nat.mul_succ,Finset.sum_range_add,Finset.sum_range_succ,ih]

private theorem high (m h t : ℕ) (ht : t < 2^m) : (2^m * h + t) / 2^m = h := by
  rw [Nat.add_comm,Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),Nat.div_eq_of_lt ht,zero_add]

private theorem low (m h t : ℕ) (ht : t < 2^m) : (2^m * h + t) % 2^m = t := by
  rw [Nat.mul_add_mod,Nat.mod_eq_of_lt ht]

theorem pow_layer_step (m k : ℕ) (A : ℕ → ℕ → ℕ → ℤ) (n i j : ℕ)
    (hn : n ≤ 2^k) (hi : i < 2^m) :
    pow (m+k) (layer m k A) n i j =
      if j / 2^m = n % 2^k then ordered m A n i (j % 2^m) else 0 := by
  induction n generalizing j with
  | zero =>
    by_cases h : j < 2^m
    · simp [pow,ordered,identity,Nat.div_eq_of_lt h,Nat.mod_eq_of_lt h]
    · have ne : j / 2^m ≠ 0 := by
        have := (Nat.le_div_iff_mul_le (Nat.two_pow_pos m)).mpr
          (show 1 * 2^m ≤ j by omega)
        omega
      simp [pow,ne,show i ≠ j by omega]
  | succ n ih =>
    have hn' : n < 2^k := hn
    rw [pow,mul,_root_.pow_add,blocks,Finset.sum_eq_single_of_mem n (Finset.mem_range.mpr hn')]
    · rw [ordered,mul]
      split <;> rename_i e
      · apply Finset.sum_congr rfl
        intro t ht
        have h := Finset.mem_range.mp ht
        simp only [ih _ hn'.le,layer,high m n t h,low m n t h,Nat.mod_eq_of_lt hn',e,↓reduceIte]
      · apply Finset.sum_eq_zero
        intro t ht
        simp [layer,high m n t (Finset.mem_range.mp ht),e]
    · intro h _ hne
      apply Finset.sum_eq_zero
      intro t ht
      simp [ih _ hn'.le,high m h t (Finset.mem_range.mp ht),Nat.mod_eq_of_lt hn',hne]

theorem pow_layer (m k : ℕ) (A : ℕ → ℕ → ℕ → ℤ) (i j : ℕ) (hi : i < 2^m) (hj : j < 2^m) :
    pow (m+k) (layer m k A) (2^k) i j = ordered m A (2^k) i j := by
  rw [pow_layer_step _ _ _ _ _ _ le_rfl hi,Nat.div_eq_of_lt hj,Nat.mod_self,Nat.mod_eq_of_lt hj]
  simp

theorem ordered_pad_min (m : ℕ) (M : ℕ → ℕ → ℤ) (n r i j : ℕ) (hj : j < 2^m) :
    ordered m (pad M n) r i j = pow m M (min r n) i j := by
  induction r generalizing j with
  | zero => simp [ordered,pow,identity]
  | succ r ih =>
    rw [ordered,pad]
    by_cases h : r < n
    · rw [min_eq_left (Nat.succ_le_of_lt h),pow,mul,mul]
      simp only [h,↓reduceIte]
      apply Finset.sum_congr rfl
      intro t ht
      rw [ih t (Finset.mem_range.mp ht),min_eq_left h.le]
    · have e := le_of_not_gt h
      simp [h,mul,identity,mul_ite,hj,ih j hj,min_eq_right e,min_eq_right (e.trans (Nat.le_succ r))]

theorem ordered_pad (m k : ℕ) (M : ℕ → ℕ → ℤ) (n i j : ℕ) (hn : n ≤ 2^k) (hj : j < 2^m) :
    ordered m (pad M n) (2^k) i j = pow m M n i j := by
  rw [ordered_pad_min _ _ _ _ _ _ hj,min_eq_right hn]

theorem pow_layer_pad (m k : ℕ) (M : ℕ → ℕ → ℤ) (n i j : ℕ)
    (hn : n ≤ 2^k) (hi : i < 2^m) (hj : j < 2^m) :
    pow (m+k) (layer m k (pad M n)) (2^k) i j = pow m M n i j := by
  rw [pow_layer _ _ _ _ _ hi hj,ordered_pad _ _ _ _ _ _ hn hj]

#print axioms pow_layer_step
#print axioms pow_layer
#print axioms ordered_pad
#print axioms pow_layer_pad
end Bridge.Workspace.Walk
