import SolverWingCut
import SolverWingChord
import SolverWingWeights

namespace TriangleTree.Balance.Zigzag
open Finset SaddleMount.AcyclicStress
noncomputable section
variable {X : Type} [DecidableEq X] {n : ℕ} (e : X ≃ Fin n)

def extend (u : X → ℝ) (i : ℕ) := if h : i < n then u (e.symm ⟨i,h⟩) else 0

theorem sum_blocks {a b : ℕ} (hb : b ≤ n) (u : X → ℝ) (v : ℕ → ℝ)
    (eq : ∀ i, v (e i).val = u i) :
    ∑ j ∈ Ico a b, v j = ∑ i ∈ pull e (block n a b), u i := by
  symm
  refine sum_bij (fun i _ => (e i).val) ?_ ?_ ?_ (fun i _ => (eq i).symm)
  · exact fun i hi => mem_Ico.mpr (inside.mp ((mem e).mp hi))
  · exact fun i _ j _ h => e.injective (Fin.ext h)
  · intro j hj
    obtain ⟨l,r⟩ := mem_Ico.mp hj
    obtain ⟨i,hi⟩ := e.surjective ⟨j,r.trans_le hb⟩
    exact ⟨i,(mem e).mpr (inside.mpr (by rw [hi]; exact ⟨l,r⟩)),congrArg Fin.val hi⟩

variable [Fintype X] (A : Stations X) (total : ∑ i, A.w i = 1)
  (gap : ∀ i j, e i < e j → A.atX i + 1 ≤ A.atX j)

omit [DecidableEq X] [Fintype X] in
theorem extend_eval (u : X → ℝ) (i : X) : extend e u (e i).val = u i := by
  simp [extend,(e i).isLt]

def chain (total : ∑ i, A.w i = 1) (gap : ∀ i j, e i < e j → A.atX i + 1 ≤ A.atX j) : Chain n where
  line := extend e A.atX
  w := extend e A.w
  positive i h := by rw [extend,dite_eq_left h]; exact A.pos _
  sum := by
    have all : pull e (block n 0 n) = univ := by
      ext i
      rw [mem,inside]
      exact iff_of_true ⟨Nat.zero_le _,(e i).isLt⟩ (mem_univ _)
    have h := sum_blocks e (a:=0) (b:=n) le_rfl A.w _ (extend_eval e A.w)
    rwa [Nat.Ico_zero_eq_range,all,total] at h
  ordered := by
    intro i j lt h
    rw [extend,dite_eq_left (lt.trans h),extend,dite_eq_left h]
    exact (lt_add_one _).trans_le (gap _ _ (by simp only [Equiv.apply_symm_apply]; exact lt))

include total gap in
theorem chord (j : Cut n) :
    (chain e A total gap).intercept (start j) (stop j) = A.mean (pull e (whole j)) := by
  obtain ⟨a,b,c⟩ := order j
  rw [Chain.intercept_mean _ (a.trans b).le,Stations.mean,Stations.mass]
  congr 1
  · exact sum_blocks e c _ _ (fun i => by simp only [chain,extend_eval])
  · exact sum_blocks e c A.w _ (extend_eval e A.w)

#print axioms chord
end
end TriangleTree.Balance.Zigzag
