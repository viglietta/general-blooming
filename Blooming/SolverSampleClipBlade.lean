import SolverSampleClipHull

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
open SaddleShell (mix3)

structure Interval where
  l : ℝ
  u : ℝ
  low : 0 ≤ l
  lt : l < u
  high : u ≤ 1

variable (F : Chart m) (s : Interval) (z : cyclic F.side F.corners)

theorem at_plane (f : d.plane i a K k A) (g : d.plane i a K k B) (x : ℝ) :
    d.plane i a K k (trim A B x) := by
  cases d <;> simp only [trim,mix3,SaddleKin.point,coords,Side.plane,leftPlane,rightPlane]
    at f g ⊢ <;> rw [f,g] <;> ring

theorem root_trim (d : Side) (A B P : V) :
    area d (trim A B s.l) (trim A B s.u) P = (s.u-s.l)*area d A B P := by
  cases d <;> simp only [area,Side.Y,Side.base,trim,SaddleKin.point,coords,mix3] <;> ring

theorem tip_trim (d : Side) (A B P Q : V) (x : ℝ) :
    area d (trim A B x) P Q = (1-x)*area d A P Q + x*area d B P Q := by
  cases d <;> simp only [area,Side.Y,Side.base,trim,SaddleKin.point,coords,mix3] <;> ring

include z in
theorem tip {x : ℝ} (l : 0 ≤ x) (u : x ≤ 1) {i j : Fin (m+1)} (w : i < j) :
    0 < area F.side (trim F.apex F.pivot x) (F.sample i) (F.sample j) := by
  have b : 0 < area F.side F.pivot (F.sample i) (F.sample j) :=
    z (0:Fin (m+2)).succ i.succ.succ j.succ.succ
      (Nat.succ_lt_succ (Nat.succ_pos _)) (Nat.succ_lt_succ (Nat.succ_lt_succ w))
  rw [tip_trim]
  rcases l.eq_or_lt with e|e
  · rw [← e,sub_zero,one_mul,zero_mul,add_zero]
    exact F.turn _ _ w
  exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr u) (F.turn _ _ w).le)
    (mul_pos e b)

def blade : Chart m where
  side := F.side
  station := F.station
  tilt := F.tilt
  rise := F.rise
  rate := F.rate
  apex := trim F.apex F.pivot s.l
  pivot := trim F.apex F.pivot s.u
  sample := F.sample
  apex_plane := at_plane F.apex_plane F.pivot_plane _
  pivot_plane := at_plane F.apex_plane F.pivot_plane _
  sample_plane := F.sample_plane
  root j := by rw [root_trim]; exact mul_pos (sub_pos.mpr s.lt) (F.root _)
  turn _ _ h := tip F z s.low (s.lt.le.trans s.high) h

theorem blade_convex : cyclic F.side (blade F s z).corners := by
  apply (blade F s z).convex
  · intro i j k a b
    exact z i.succ.succ j.succ.succ k.succ.succ (Nat.succ_lt_succ (Nat.succ_lt_succ a))
      (Nat.succ_lt_succ (Nat.succ_lt_succ b))
  exact fun _ _ w => tip F z (s.low.trans s.lt.le) s.high w

theorem base_in : Deck.base F ⊆ nodes F := by
  rintro _ (rfl|h)
  · exact ⟨0,rfl⟩
  exact ⟨(0:Fin (m+2)).succ,h⟩

theorem base_at {x : ℝ} (p : 0 ≤ x) (q : x ≤ 1) :
    coords (trim F.apex F.pivot x) ∈ convexHull ℝ (Deck.base F) := by
  have u : coords F.apex ∈ convexHull ℝ (Deck.base F) := subset_convexHull ℝ _ (.inl rfl)
  have v : coords F.pivot ∈ convexHull ℝ (Deck.base F) := subset_convexHull ℝ _ (.inr rfl)
  exact convex_convexHull ℝ _ u v (sub_nonneg.mpr q) p (by ring)

theorem shorter : Deck.base (blade F s z) ⊆ convexHull ℝ (Deck.base F) := by
  rintro p (rfl|e)
  · exact base_at F s.low (s.lt.le.trans s.high)
  rw [show p = coords (blade F s z).pivot from e]
  exact base_at F (s.low.trans s.lt.le) s.high

theorem sub (q : (blade F s z).contains P) : F.contains P := by
  have b := (shorter F s z).trans (convexHull_mono (base_in F))
  apply contains F z
  refine Chart.convex_mem q (convex_convexHull ℝ _) (b (.inl rfl)) (b (.inr rfl)) ?_
  exact fun j => subset_convexHull ℝ _ ⟨j.succ.succ,congrArg coords (station F j).symm⟩

#print axioms blade_convex
#print axioms sub

end Clip
end TriangleTree.FanSample
