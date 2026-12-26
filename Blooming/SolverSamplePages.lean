import SolverSampleOriented

noncomputable section
namespace TriangleTree.FanSample
open SaddleKin hiding stop
open scoped Classical
set_option maxHeartbeats 420000
set_option synthInstance.maxSize 512

open FreeNet.Distributed.Twelve
open Book.Attach Balance.Zigzag
namespace Deck

variable {n : ℕ} (C : Balance.Chain n) (d : Side) {r : ℝ} {j k : Cut n} {p : Pt}

theorem nested (a : j < k) :
    start j ≤ start k ∧ stop k ≤ stop j ∧ (tip j ≤ start k ∨ stop k ≤ tip j) := by
  have b : j.val < k.val := a
  unfold tip start stop
  split <;> omega

theorem page_side (s : 0 < r) (j : Cut n) :
    ∀ z ∈ vertices (page C d r j), -chord C d r (start j) (stop j) z ≤ 0 := by
  obtain ⟨a,b,c⟩ := order j
  rintro z (rfl|rfl|h)
  · exact neg_nonpos.mpr (inner C d s a b c).le
  · exact neg_nonpos.mpr (first_zero C d).ge
  rw [Set.mem_singleton_iff] at h
  rw [h]
  exact neg_nonpos.mpr (last_zero C d).ge

theorem page_page_lt (s : 0 < r) (a : j < k)
    (u : p ∈ convexHull ℝ (vertices (page C d r j)))
    (v : p ∈ convexHull ℝ (vertices (page C d r k))) :
    p ∈ convexHull ℝ (vertices (page C d r j) ∩ vertices (page C d r k)) := by
  refine intersect (negative (chord_linear C d)) ?_ (page_side C d s k) u v
  obtain ⟨i,g,h⟩ := nested a
  obtain ⟨x,y,b⟩ := order j
  obtain ⟨X,Y,B⟩ := order k
  have L : coords (vertex C d r (start k)) ∈ vertices (page C d r k) := by simp [vertices,page]
  have R : coords (vertex C d r (stop k)) ∈ vertices (page C d r k) := by simp [vertices,page]
  rintro z (rfl|rfl|e)
  · exact outer_closed C d s (X.trans Y) B (y.le.trans b) h L R
  · exact outer_closed C d s (X.trans Y) B ((x.trans y).le.trans b) (.inl i) L R
  rw [Set.mem_singleton_iff] at e
  rw [e]
  exact outer_closed C d s (X.trans Y) B b (.inr g) L R

theorem page_page (s : 0 < r)
    (u : p ∈ convexHull ℝ (vertices (page C d r j)))
    (v : p ∈ convexHull ℝ (vertices (page C d r k))) :
    p ∈ convexHull ℝ (vertices (page C d r j) ∩ vertices (page C d r k)) := by
  rcases lt_trichotomy j k with a|a|a
  · exact page_page_lt C d s a u v
  · subst k
    rwa [Set.inter_self]
  rw [Set.inter_comm]
  exact page_page_lt C d s a v u

#print axioms page_page

end Deck
end TriangleTree.FanSample
