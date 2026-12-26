import SolverBoundaryStationaryLimit

namespace FiniteDrawing.FiniteZero.Boundary
open Filter Topology Set Metric
noncomputable section

open Finset
variable {P : Type} [TopologicalSpace P]

theorem leading {n j : ℕ} (c : P → ℕ → ℝ) (cont : ∀ i, Continuous (fun p => c p i))
    (hj : j ≤ n) (above : ∀ p i, j < i → i ≤ n → c p i = 0)
    {S : Set (P × ℝ)} (pos : ∀ w ∈ S, 0 < w.2)
    (rel : ∀ w ∈ S, (∑ i ∈ Finset.range (n+1), c w.1 i * w.2⁻¹ ^ i) = 0)
    {p : P} (lim : (p,(0 : ℝ)) ∈ closure S) : c p j = 0 := by
  let Q (w : P × ℝ) := ∑ i ∈ Finset.range (n+1), c w.1 i * w.2 ^ (j-i)
  have cq : Continuous Q := continuous_finsetSum _ fun i _ =>
    ((cont i).comp continuous_fst).mul (continuous_snd.pow _)
  have sub : S ⊆ {w | Q w = 0} := by
    intro w hw
    change Q w = 0
    calc
      Q w = w.2 ^ j * ∑ i ∈ Finset.range (n+1), c w.1 i * w.2⁻¹ ^ i := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i hi => ?_
        rcases le_or_gt i j with le|gt
        · rw [pow_sub₀ _ (pos w hw).ne' le,inv_pow]
          ring
        · rw [above _ _ gt (Nat.le_of_lt_succ (Finset.mem_range.mp hi)),zero_mul,zero_mul,mul_zero]
      _ = 0 := by rw [rel w hw,mul_zero]
  have z : Q (p,0) = 0 := closure_minimal sub (isClosed_eq cq continuous_const) lim
  unfold Q at z
  rw [sum_eq_single_of_mem j (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))] at z
  · simpa using z
  · intro i hi ne
    rcases lt_or_gt_of_ne ne with lt|gt
    · simp [zero_pow (Nat.sub_pos_of_lt lt).ne']
    · simp [above _ _ gt (Nat.le_of_lt_succ (Finset.mem_range.mp hi))]

def eval2 (M N : ℕ) (c : P → ℕ → ℕ → ℝ) (p : P) (t y : ℝ) :=
  ∑ i ∈ Finset.range (M+1), ∑ j ∈ Finset.range (N+1), c p i j * t^i * y^j

theorem top_coeff {M N A B : ℕ} {c : P → ℕ → ℕ → ℝ}
    (cont : ∀ i j, Continuous (fun p => c p i j)) (ha : A ≤ M) (hb : B ≤ N)
    (above : ∀ p, ∀ i ≤ M, ∀ j ≤ N, A < i ∨ A = i ∧ B < j → c p i j = 0)
    {p : P} (h : (p,(0 : ℝ)) ∈ closure (outer (eval2 M N c))) : c p A B = 0 := by
  have cols (a : P) (j : ℕ) (lt : B < j) (le : j ≤ N) : c a A j = 0 :=
    above a _ ha j le (.inr ⟨rfl,lt⟩)
  apply leading (fun p => c p A) (cont A) hb cols (S:=outer (eval2 M N c)) (fun _ hw => hw.1) _ h
  intro w hw
  let f (p : P) (i : ℕ) := ∑ j ∈ Finset.range (N+1), c p i j * w.2⁻¹ ^ j
  have cf (i : ℕ) : Continuous (fun p => f p i) :=
    continuous_finsetSum _ fun j _ => (cont i j).mul continuous_const
  have high (a i) (hi : A < i) (le : i ≤ M) : f a i = 0 := by
    apply sum_eq_zero
    intro j hj
    rw [above a i le j (Nat.le_of_lt_succ (Finset.mem_range.mp hj)) (.inl hi),zero_mul]
  apply leading f cf ha high (S:=inner (eval2 M N c) w.2⁻¹) (fun _ hu => hu.1) _ hw.2
  intro u hu
  refine Eq.trans ?_ hu.2
  unfold eval2 f
  apply Finset.sum_congr rfl
  intro i _
  rw [sum_mul]
  exact Finset.sum_congr rfl fun _ _ => mul_right_comm _ _ _

#print axioms leading
#print axioms top_coeff

end
end FiniteDrawing.FiniteZero.Boundary
