import SolverSampleClipBlade

noncomputable section
namespace TriangleTree.FanSample
open SaddleKin Crossing
open scoped Classical
set_option maxHeartbeats 420000
set_option synthInstance.maxSize 512

namespace Clip
open Deck (Pt)
variable {d : Side} {A B C P : V} {i a K k : ℝ} {m : ℕ}

open Book.Attach (trim)
variable (F : Chart m) (s : Interval) (z : cyclic F.side F.corners)

theorem at_base (q : (blade F s z).contains P) (h : coords P ∈ convexHull ℝ (Deck.base F)) :
    coords P ∈ convexHull ℝ (Deck.base (blade F s z)) := by
  have v := Deck.nonneg (Deck.negative (Deck.linear F)) (s:=Deck.base F) (by
    rintro x (rfl|e)
    · change 0 ≤ -area F.side F.apex F.pivot F.apex; simp [area]
    rw [show x = coords F.pivot from e]
    exact neg_nonneg.mpr (F.diagonal _).le) h
  have nz : area F.side F.apex F.pivot P ≤ 0 := neg_nonneg.mp v
  let D := blade F s z
  have w : D.test D.pivot (coords P) ≤ 0 := by
    change area F.side (trim F.apex F.pivot s.l) (trim F.apex F.pivot s.u) P ≤ 0
    rw [root_trim]
    exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr s.lt.le) nz
  let U := Deck.base D ∪ Set.range (coords ∘ D.sample)
  have m : coords P ∈ convexHull ℝ U := by
    refine Chart.convex_mem q (convex_convexHull ℝ _) ?_ ?_ ?_
    · exact subset_convexHull ℝ _ (.inl (.inl rfl))
    · exact subset_convexHull ℝ _ (.inl (.inr rfl))
    exact fun j => subset_convexHull ℝ _ (.inr ⟨j,rfl⟩)
  have f := Deck.constrained (Deck.linear D) (s:=U) (t:=Deck.base D) (by
    rintro x (b|⟨j,rfl⟩)
    · refine ⟨?_,fun _ => b⟩
      rcases b with h|h
      · rw [h]; change 0 ≤ area D.side D.apex D.pivot D.apex; simp [area]
      rw [show x = coords D.pivot from h]
      exact (D.diagonal _).ge
    exact ⟨(D.root j).le,fun h => ((D.root j).ne' h).elim⟩) m
  exact convexHull_mono Set.inter_subset_right (f.2 (le_antisymm w f.1))

theorem positive {f : Pt → ℝ} {u : Set Pt} {x : Pt}
    (v : Deck.LinearTest f) (h : ∀ p ∈ u, 0 < f p) (a : x ∈ convexHull ℝ u) : 0 < f x := by
  have m := Deck.constrained v (s:=u) (t:=∅)
    (fun p hp => ⟨(h p hp).le,fun e => ((h p hp).ne' e).elim⟩) a
  rcases m.1.eq_or_lt with e|e
  · have b := m.2 e.symm
    rw [Set.inter_empty,convexHull_empty] at b
    exact False.elim b
  exact e

theorem no_apex (q : (blade F s z).contains F.apex) (l : 0 < s.l) : False := by
  have h := at_base F s z q (subset_convexHull ℝ _ (.inl rfl))
  have u (x : ℝ) (a : 0 < x) :
      0 < test F.side (F.sample 0) F.apex (coords (trim F.apex F.pivot x)) := by
    change 0 < area F.side (F.sample 0) F.apex (trim F.apex F.pivot x)
    rw [cycle,tip_trim]
    have w : area F.side F.apex (F.sample 0) F.apex = 0 := by simp [area]
    rw [w,mul_zero,zero_add,cycle]
    exact mul_pos a (F.root 0)
  have w := positive (linear (d:=F.side) (A:=F.sample 0) (B:=F.apex)) (by
    rintro p (rfl|e)
    · exact u _ l
    rw [show p = coords (blade F s z).pivot from e]
    exact u _ (l.trans s.lt)) h
  change 0 < area F.side (F.sample 0) F.apex F.apex at w
  unfold area at w
  linarith only [w]

theorem no_pivot (q : (blade F s z).contains F.pivot) (l : s.u < 1) : False := by
  have h := at_base F s z q (subset_convexHull ℝ _ (.inr rfl))
  have u (x : ℝ) (a : x < 1) :
      0 < test F.side F.pivot (F.sample 0) (coords (trim F.apex F.pivot x)) := by
    change 0 < area F.side F.pivot (F.sample 0) (trim F.apex F.pivot x)
    rw [cycle,tip_trim]
    have w : area F.side F.pivot F.pivot (F.sample 0) = 0 := by simp [area]
    rw [w,mul_zero,add_zero]
    exact mul_pos (sub_pos.mpr a) (F.root 0)
  have w := positive (linear (d:=F.side) (A:=F.pivot) (B:=F.sample 0)) (by
    rintro p (rfl|e)
    · exact u _ (s.lt.trans l)
    rw [show p = coords (blade F s z).pivot from e]
    exact u _ l) h
  change 0 < area F.side F.pivot (F.sample 0) F.pivot at w
  simp [area] at w

#print axioms no_apex
#print axioms no_pivot

end Clip
end TriangleTree.FanSample
