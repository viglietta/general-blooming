import SolverBookPage
import SolverBookHub

noncomputable section
namespace TriangleTree.FanSample
open SaddleKin
open scoped Classical
set_option maxHeartbeats 420000
set_option synthInstance.maxSize 512

open FreeNet.Distributed.Twelve
open Book.Attach Balance.Zigzag
namespace Deck

abbrev Pt := SaddleShell.Point

def vertices (f : Face) : Set Pt := {f.apex,f.lo,f.hi}

theorem atPoint_mem (f : Face) {w : Weights}
    (a : 0 ≤ w.a) (b : 0 ≤ w.b) (c : w.a+w.b ≤ 1) :
    f.atPoint w ∈ convexHull ℝ (vertices f) := by
  have H := convex_convexHull ℝ (vertices f)
  have L : f.apex ∈ convexHull ℝ (vertices f) := subset_convexHull ℝ _ (by simp [vertices])
  have M : f.lo ∈ convexHull ℝ (vertices f) := subset_convexHull ℝ _ (by simp [vertices])
  have R : f.hi ∈ convexHull ℝ (vertices f) := subset_convexHull ℝ _ (by simp [vertices])
  rcases (add_nonneg a b).eq_or_lt with z|z
  · rw [Face.atPoint,show w.a = 0 by linarith only [a,b,z],
      show w.b = 0 by linarith only [a,b,z]]
    simpa only [zero_smul,zero_add,sub_zero,one_smul] using R
  have h := H L M (div_nonneg a z.le) (div_nonneg b z.le)
    (by rw [← add_div,div_self z.ne'])
  have t := H h R z.le (sub_nonneg.mpr c) (by ring)
  unfold Face.atPoint
  rwa [smul_add,smul_smul,smul_smul,mul_div_cancel₀ _ z.ne',mul_div_cancel₀ _ z.ne',
    ← sub_sub] at t

def LinearTest (f : Pt → ℝ) : Prop :=
  ∀ a b : ℝ, a+b=1 → ∀ p q, f (a • p + b • q) = a*f p+b*f q

variable {f : Pt → ℝ} {s t : Set Pt} {p : Pt}

theorem negative (h : LinearTest f) : LinearTest (fun q => -f q) := by
  intro a b e p q
  dsimp only
  rw [h _ _ e]
  ring

theorem constrained (h : LinearTest f)
    (l : ∀ z ∈ s, 0 ≤ f z ∧ (f z = 0 → z ∈ t)) (a : p ∈ convexHull ℝ s) :
    0 ≤ f p ∧ (f p = 0 → p ∈ convexHull ℝ (s ∩ t)) := by
  suffices sub : convexHull ℝ s ⊆ {z | 0 ≤ f z ∧ (f z = 0 → z ∈ convexHull ℝ (s ∩ t))}
      from sub a
  refine convexHull_min (fun z u => ⟨(l z u).1,
    fun e => subset_convexHull ℝ _ ⟨u,(l z u).2 e⟩⟩) ?_
  rintro x ⟨hx,rx⟩ y ⟨hy,ry⟩ b c hb hc e
  have i := mul_nonneg hb hx
  have j := mul_nonneg hc hy
  refine ⟨(add_nonneg i j).trans_eq (h _ _ e _ _).symm,fun k => ?_⟩
  rw [h _ _ e] at k
  rcases hb.eq_or_lt with z|z
  · rw [← z,show c = 1 by linarith only [e,z],zero_smul,zero_add,one_smul]
    rw [← z,show c = 1 by linarith only [e,z],zero_mul,one_mul,zero_add] at k
    exact ry k
  have r := rx ((mul_eq_zero.mp (show b*f x = 0 by linarith only [k,i,j])).resolve_left z.ne')
  rcases hc.eq_or_lt with g|g
  · rw [← g,show b = 1 by linarith only [e,g],zero_smul,add_zero,one_smul]
    exact r
  have w := ry ((mul_eq_zero.mp (show c*f y = 0 by linarith only [k,i,j])).resolve_left g.ne')
  exact convex_convexHull ℝ _ r w hb hc e

theorem nonneg (h : LinearTest f) (u : ∀ z ∈ s, 0 ≤ f z) (a : p ∈ convexHull ℝ s) :
    0 ≤ f p :=
  (constrained (t:=s) h (fun z h => ⟨u z h,fun _ => h⟩) a).1

theorem intersect (h : LinearTest f)
    (l : ∀ z ∈ s, 0 ≤ f z ∧ (f z = 0 → z ∈ t)) (u : ∀ z ∈ t, f z ≤ 0)
    (a : p ∈ convexHull ℝ s) (b : p ∈ convexHull ℝ t) :
    p ∈ convexHull ℝ (s ∩ t) := by
  obtain ⟨i,j⟩ := constrained h l a
  have k := nonneg (negative h) (fun z hz => neg_nonneg.mpr (u z hz)) b
  exact j (le_antisymm (neg_nonneg.mp k) i)

#print axioms atPoint_mem
#print axioms intersect

end Deck
end TriangleTree.FanSample
