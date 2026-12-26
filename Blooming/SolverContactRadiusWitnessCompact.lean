import SolverContactRadiusWitnessCode

namespace FiniteDrawing.FiniteZero.ContactRadius.Shell.Pair
open Complexity Bridge.Workspace LeanCanny.ETR Set
open SectionTerms (locus)
open Layout (fst snd slacks early late root objective)
noncomputable section

variable {m n k : ℕ} {P : Term} {le : m ≤ n}

private theorem abs_limit {x B : ℝ} (pos : 1 ≤ B) (le : x^2 ≤ B) : |x| ≤ B := by
  rcases le_total |x| 1 with h|h
  · exact h.trans pos
  · exact (le_self_pow₀ h (by decide : 2 ≠ 0)).trans ((sq_abs x).le.trans le)

private theorem pack_bound {d : ℕ} {p : Layout.Input d m} {B : ℝ} (pos : 0 ≤ B)
    (a : ∀ i, |fst d m p i| ≤ B) (b : ∀ i, |snd d m p i| ≤ B)
    (c : ∀ i, |slacks d m p i| ≤ B) (w : |root d m p| ≤ B)
    (e : |early d m p| ≤ B) (l : |late d m p| ≤ B) :
    p ∈ Metric.closedBall 0 B := by
  rw [Metric.mem_closedBall,dist_pi_le_iff pos]
  intro i
  rw [Real.dist_eq,Pi.zero_apply,sub_zero]
  by_cases left : i.val < d
  · exact a ⟨i.val,left⟩
  by_cases right : i.val < d+d
  · simpa only [snd,Nat.add_sub_of_le (le_of_not_gt left)] using b ⟨i.val-d,by omega⟩
  by_cases slack : i.val < d+d+m
  · simpa only [slacks,Nat.add_sub_of_le (le_of_not_gt right)] using c ⟨i.val-(d+d),by omega⟩
  by_cases h : i.val = d+d+m
  · rw [show i = ⟨d+d+m,by unfold Layout.dim; omega⟩ from Fin.ext h]
    exact w
  by_cases j : i.val = d+d+m+1
  · rw [show i = ⟨d+d+m+1,by unfold Layout.dim; omega⟩ from Fin.ext j]
    exact e
  have hi := i.isLt
  unfold Layout.dim at hi
  rw [show i = ⟨d+d+m+2,by unfold Layout.dim; omega⟩ from Fin.ext (show i.val = d+d+m+2 by omega)]
  exact l

theorem compact_witnesses (le : m ≤ n) (k : ℕ) (P : Term) :
    IsCompact (witnesses n m k P) := by
  obtain ⟨R,hR⟩ := (compact_code n (outer k) P).isBounded.subset_closedBall 0
  obtain ⟨B,br,one,t,u,v⟩ : ∃ B : ℝ, R ≤ B ∧ 1 ≤ B ∧ size k ≤ B ∧
      size (thrice k) ≤ B ∧ (size (twice k))⁻¹ ≤ B := by
    refine ⟨max R (max 1 (max (size k) (max (size (thrice k)) ((size (twice k))⁻¹)))),
      ?_,?_,?_,?_,?_⟩ <;> simp
  have pos := zero_le_one.trans one
  have bound (z : Packet n (outer k)) (hz : z ∈ state n (outer k) P) (i : Fin (len n k)) :
      |z i| ≤ B := by
    have near := Metric.closedBall_subset_closedBall br (hR hz)
    simpa [Real.dist_eq] using (dist_pi_le_iff pos).mp (Metric.mem_closedBall.mp near) i
  apply (isCompact_closedBall (0 : Data n m k) B).of_isClosed_subset
    (isClosed_eq (SectionTerms.degree _ _).continuous continuous_const)
  intro p hp
  obtain ⟨hx,hy,hx',hy',hc,each⟩ := (witnesses_iff le p).mp hp
  apply pack_bound pos (bound _ hx) (bound _ hy)
  · intro i
    apply abs_limit one
    have b := (each i).symm.trans hc
    exact ((le_add_of_nonneg_left (sq_nonneg _)).trans_eq b).trans v
  · exact abs_limit one (hc.le.trans v)
  · exact abs_limit one (((le_add_of_nonneg_left (penalty_nonneg _ _)).trans_eq hx').trans t)
  · exact abs_limit one (((le_add_of_nonneg_left (penalty_nonneg _ _)).trans_eq hy').trans u)

#print axioms compact_witnesses
end
end FiniteDrawing.FiniteZero.ContactRadius.Shell.Pair
