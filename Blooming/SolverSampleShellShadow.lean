import SolverSampleShellStrength

noncomputable section
namespace TriangleTree.Book.Jacket
open SaddleShell
open scoped Classical
open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open Comparisons Comparisons.Wing FanSample Layout Spread
set_option maxHeartbeats 340000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 512

variable {k : ℕ} {I : SingleCut.Instance k} {μ : ℝ}

open Growth Growth.Cover Output Set
open TriangleTree.Blade.Joint (Corner)
open FanSample.Deck (vertices)
set_option synthInstance.maxHeartbeats 100000

open TriangleTree.Blade.Joint.Error (Close)
open Quilt (hull)

namespace Gauge
variable {α : Type} {S : Set α} {p : α → Point} {U : Station μ} {R u : ℝ}

theorem full {x : Point} (l : ∀ i ∈ S, U.leverage (p i) = 1)
    (a : x ∈ hull p S) : U.leverage x = 1 := by
  have h : Convex ℝ {y | U.leverage y = 1} := by
    intro y hy z hz s t _ _ k
    change U.leverage y = 1 at hy
    change U.leverage z = 1 at hz
    change U.leverage _ = 1
    rw [U.leverage_test _ _ k,hy,hz,mul_one,mul_one,k]
  exact convexHull_min (by rintro _ ⟨i,w,rfl⟩; exact l _ w) h a

theorem mix_dist (a b : ℝ) (l : 0 ≤ a) (r : 0 ≤ b) (P Q X Y : Point) :
    dist (a • P + b • Q) (a • X + b • Y) ≤ a * dist P X + b * dist Q Y := by
  rw [dist_eq_norm,dist_eq_norm,dist_eq_norm,
    show a • P + b • Q - (a • X + b • Y) = a • (P-X) + b • (Q-Y) by
      simp only [smul_sub]; abel]
  simpa only [norm_smul,Real.norm_eq_abs,abs_of_nonneg l,abs_of_nonneg r] using
    norm_add_le (a • (P-X)) (b • (Q-Y))

theorem near_convex {s : Set Point} (L : Placement) (h : Convex ℝ s) :
    Convex ℝ {x | ∃ y ∈ s, dist (L.f x) y ≤ 4*R*U.leverage x} := by
  rintro x ⟨z,a,b⟩ y ⟨w,c,d⟩ l r k e t
  refine ⟨_,h a c k e t,?_⟩
  have f : Fill.Blend L.f := by
    intro v w g x y
    rw [show v = 1-w by linarith only [g]]
    exact L.affine x y w
  rw [f _ _ t,U.leverage_test _ _ t]
  exact (mix_dist l r k e _ _ _ _).trans
    ((add_le_add (mul_le_mul_of_nonneg_left b k) (mul_le_mul_of_nonneg_left d e)).trans_eq
      (by ring))

theorem near {x : Point} (r : 0 < R) (l : ∀ i ∈ S, Close (p i) R)
    (m : ∀ i ∈ S, U.carries (p i))
    (j : ∀ i ∈ S, U.leverage (p i) = 0 ∨ U.leverage (p i) = 1)
    (a : x ∈ hull p S) (b : U.leverage x < 1) (z : u ∈ Icc (0:ℝ) 1) :
    ∃ y ∈ hull p {i ∈ S | U.leverage (p i) = 0},
      dist ((U.move u).f x) y ≤ 4*R*U.leverage x := by
  have e : ∃ i ∈ S, U.leverage (p i) = 0 := by
    by_contra! h
    exact b.ne (full (fun i g => (j i g).resolve_left (h i g)) a)
  obtain ⟨i,h,t⟩ := e
  refine convexHull_min ?_ (near_convex (U:=U) (R:=R) (U.move u) (convex_convexHull ℝ _)) a
  rintro _ ⟨v,k,rfl⟩
  rcases j v k with w|w
  · refine ⟨_,subset_convexHull ℝ _ ⟨v,⟨k,w⟩,rfl⟩,?_⟩
    rw [Station.still w (m _ k) z,dist_self,w,mul_zero]
  refine ⟨_,subset_convexHull ℝ _ ⟨i,⟨h,t⟩,rfl⟩,?_⟩
  have d := sq_lower ((U.move u).f (p v)) ((U.move u).f (p i))
  rw [(U.move u).rigid] at d
  have q := le_of_sq_le_sq (d.trans (span_sq (l _ k) (l _ h))) (by positivity)
  rw [Station.still t (m _ h) z] at q
  rw [w]
  linarith only [q,r]

#print axioms near
end Gauge
end TriangleTree.Book.Jacket
