import GateTriScore

noncomputable section
namespace ContinuousBlooming.Drawings.Integer.Gate.Tri
open TriangleTree TriangleTree.SmallTest
open TriangleTree.Book TriangleTree.Book.Spine
open TriangleTree.Blade.Joint (starts)
open SaddleShell SaddleShell.DividerMotion SaddleShell.ActualFaces
open Set FiniteDrawing
open FanSample.Deck (vertices)
open scoped Classical
set_option maxHeartbeats 430000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 100000

variable {w : Point → ℝ} {S T : Set Point}

theorem control (b : Blend w) (g : ∀ x ∈ S, 0 ≤ w x ∧ (w x = 0 ↔ x ∈ T))
    (a : T ⊆ S) :
    ∀ x ∈ convexHull ℝ S, 0 ≤ w x ∧ (w x = 0 ↔ x ∈ convexHull ℝ T) := by
  have s : convexHull ℝ S ⊆ {x | 0 ≤ w x ∧ (w x = 0 → x ∈ convexHull ℝ T)} := by
    refine convexHull_min ?_ ?_
    · intro x h
      exact ⟨(g x h).1,fun e => subset_convexHull ℝ _ ((g x h).2.mp e)⟩
    rintro x ⟨hx,l⟩ y ⟨hy,r⟩ p q hp hq e
    change 0 ≤ w _ ∧ _
    rw [b x y p q e]
    have u := mul_nonneg hp hx
    have v := mul_nonneg hq hy
    refine ⟨add_nonneg u v,?_⟩
    intro z
    rcases hp.eq_or_lt with k|k
    · subst p
      rw [zero_add] at e
      subst q
      simp only [zero_smul,zero_add,one_smul]
      exact r (by simpa using z)
    rcases hq.eq_or_lt with j|j
    · subst q
      rw [add_zero] at e
      subst p
      simp only [zero_smul,add_zero,one_smul]
      exact l (by simpa using z)
    exact convex_convexHull ℝ _ (l ((mul_eq_zero.mp (show p * w x = 0 by linarith)).resolve_left k.ne'))
      (r ((mul_eq_zero.mp (show q * w y = 0 by linarith)).resolve_left j.ne')) hp hq e
  have t : convexHull ℝ T ⊆ {x | w x = 0} := by
    refine convexHull_min (fun x h => (g x (a h)).2.mpr h) ?_
    intro x hx y hy p q hp hq e
    change w x = 0 at hx
    change w y = 0 at hy
    change w _ = 0
    rw [b x y p q e,hx,hy,mul_zero,mul_zero,zero_add]
  exact fun _ h => ⟨(s h).1,(s h).2,fun z => t z⟩

def Supported (S T : Set Point) := ∀ P ∈ S, ∀ Q ∈ S, ∀ t ∈ Ioo (0:ℝ) 1,
    mix3 P Q t ∈ T → P ∈ T ∧ Q ∈ T

theorem supported {f : Face} (d : 0 < Spine.size f) (r : T ⊆ vertices f) :
    Supported (convexHull ℝ (vertices f)) (convexHull ℝ T) := by
  obtain ⟨w,b,g⟩ := scores d T
  have e := control b g r
  intro x hx y hy t ht z
  have j := (e _ (convexHull_mono r z)).2.mpr z
  change w ((1 - t) • x + t • y) = 0 at j
  rw [b _ _ _ _ (by ring)] at j
  obtain ⟨l,h⟩ := zero_mix (e _ hx).1 (e _ hy).1 ht j
  exact ⟨(e _ hx).2.mp l,(e _ hy).2.mp h⟩

theorem corner {f : Face} (d : 0 < Spine.size f) {x : Point} (a : x ∈ vertices f) :
    IsCorner (convexHull ℝ (vertices f)) x := by
  have z := supported d (singleton_subset_iff.mpr a)
  rw [convexHull_singleton] at z
  exact ⟨subset_convexHull ℝ _ a,fun p hp q hq t ht h => z p hp q hq t ht h⟩

#print axioms corner
end ContinuousBlooming.Drawings.Integer.Gate.Tri
end
