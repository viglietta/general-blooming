import SolverContactRadiusHeight

namespace FiniteDrawing.FiniteZero.ContactRadius
open Finset Thom Bridge.Workspace.Extremum
noncomputable section

abbrev Table := ℕ → ℕ → ℕ → ℤ
def realTable (q : Table) : Coefficients := fun i j => row (q i j)
def middle (D R : ℕ) (q : Table) (i j : ℕ) := plug D R (q i j)
def finalRow (N D R L : ℕ) (q : Table) (i : ℕ) := clear N L (middle D R q i)

variable {n N D R L S H : ℕ} {q : Table}

def Active (n N D : ℕ) (q : Table) := ∃ i ≤ n, ∃ j ≤ N, ∃ k ≤ D, q i j k ≠ 0
def Height (n N D H : ℕ) (q : Table) :=
  ∀ i ≤ n, ∀ j ≤ N, ∀ k ≤ D, (q i j k).natAbs ≤ H

theorem middle_eq (N D R : ℕ) (q : Table) (i : ℕ) (v : ℝ) :
    value N (row (middle D R q i)) v = twoValue N D (realTable q i) R v := by
  unfold twoValue
  refine congrArg (fun g => value N g v) ?_
  exact funext fun j => plug_eq _ _ _

theorem finalRow_eq (hp : 0 < L) (N D R : ℕ) (q : Table) (i : ℕ) :
    row (finalRow N D R L q) i =
      (L : ℝ)^N * twoValue N D (realTable q i) R (L : ℝ)⁻¹ := by
  unfold row finalRow
  rw [clear_eq hp,middle_eq]

theorem equation_eq (hp : 0 < L) (n N D R : ℕ) (q : Table) (u : ℝ) :
    value n (row (finalRow N D R L q)) u =
      (L : ℝ)^N * equation n N D (realTable q) R u (L : ℝ)⁻¹ := by
  rw [equation,value,value,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [finalRow_eq hp,mul_assoc]

theorem leading_index (nz : Active n N D q) :
    ∃ i ≤ n, (∃ j ≤ N, ∃ k ≤ D, q i j k ≠ 0) ∧
      ∀ l, i < l → l ≤ n → ∀ t v, twoValue N D (realTable q l) t v = 0 := by
  classical
  let I := (range (n+1)).filter (fun i => ∃ j ≤ N, ∃ k ≤ D, q i j k ≠ 0)
  have mem (i) : i ∈ I ↔ i ≤ n ∧ ∃ j ≤ N, ∃ k ≤ D, q i j k ≠ 0 := by simp [I]
  obtain ⟨i,hi,live⟩ := nz
  obtain ⟨m,hm,top⟩ := exists_max_image I id ⟨i,(mem i).mpr ⟨hi,live⟩⟩
  obtain ⟨le,good⟩ := (mem m).mp hm
  refine ⟨m,le,good,?_⟩
  intro l high lo t v
  have zero (j) (hj : j ≤ N) (k) (hk : k ≤ D) : q l j k = 0 := by
    by_contra ne
    exact high.not_ge (top l ((mem l).mpr ⟨lo,j,hj,k,hk,ne⟩))
  unfold twoValue value
  apply sum_eq_zero
  intro j hj
  apply mul_eq_zero_of_left
  apply sum_eq_zero
  intro k hk
  simp [realTable,row,zero j (Nat.le_of_lt_succ (mem_range.mp hj))
    k (Nat.le_of_lt_succ (mem_range.mp hk))]

theorem integer_cuts (nz : Active n N D q) (height : Height n N D H q)
    (hr : H+1 < R) (hl : grow D H R + 1 < L)
    (hs : grow N (grow D H R) L + 1 < S) :
    ∃ i j, Cuts n N D i j (realTable q) R S (L : ℝ)⁻¹ := by
  obtain ⟨i,hi,someRow,above⟩ := leading_index nz
  have power : ∃ b ≤ N, ∃ k ≤ D, realTable q i b k ≠ 0 := by
    obtain ⟨j,hj,k,hk,ne⟩ := someRow
    exact ⟨j,hj,k,hk,by simpa [realTable,row] using ne⟩
  obtain ⟨b,hb,below,k,hk,coef⟩ := first_row power
  have nzr : ∃ l ≤ D, q i b l ≠ 0 := ⟨k,hk,by simpa [realTable,row] using coef⟩
  have hp : 0 < R := by omega
  have lp : 0 < L := by omega
  have hL : 0 < (L : ℝ) := Nat.cast_pos.mpr lp
  have clearR (t : ℝ) (ht : (R : ℝ) ≤ t) : value D (realTable q i b) t ≠ 0 :=
    large_ne nzr (height i hi b hb) (lt_of_lt_of_le (by exact_mod_cast hr) ht)
  have bound (l : ℕ) (lo : l ≤ n) (j : ℕ) (hj : j ≤ N) :
      (middle D R q l j).natAbs ≤ grow D H R := plug_bound hp (height l lo j hj)
  have active : ∃ j ≤ N, middle D R q i j ≠ 0 := by
    refine ⟨b,hb,?_⟩
    intro bad
    apply clearR _ le_rfl
    change value D (row (q i b)) (R : ℝ) = 0
    rw [← plug_eq]
    exact_mod_cast (show plug D R (q i b) = 0 from bad)

  have away (v : ℝ) (pos : 0 < v) (small : v ≤ (L : ℝ)⁻¹) :
      twoValue N D (realTable q i) R v ≠ 0 := by
    rw [← middle_eq]
    exact small_ne active (bound i hi) hl pos small
  have last : ∃ l ≤ n, finalRow N D R L q l ≠ 0 := by
    refine ⟨i,hi,?_⟩
    intro bad
    have e := finalRow_eq lp N D R q i
    apply mul_ne_zero (pow_ne_zero N hL.ne') (away _ (inv_pos.mpr hL) le_rfl)
    rw [← e,row,bad,Int.cast_zero]
  have finalBound (l) (lo : l ≤ n) :
      (finalRow N D R L q l).natAbs ≤ grow N (grow D H R) L :=
    clear_bound lp (bound l lo)
  refine ⟨i,b,hi,above,hb,below,clearR,inv_pos.mpr hL,fun v vp lt => away v vp lt.le,?_⟩
  intro u hu zero
  apply large_ne last finalBound (lt_of_lt_of_le (by exact_mod_cast hs) hu)
  rw [equation_eq lp,zero,mul_zero]

#print axioms integer_cuts
end
end FiniteDrawing.FiniteZero.ContactRadius
