import SolverBookBridgeProfile

noncomputable section
namespace TriangleTree.Book.BridgeMotion
open SaddleShell Set Real
open scoped Classical
set_option maxHeartbeats 210000
set_option synthInstance.maxSize 512
variable {S t x d p u : ℝ}

open Blade.Joint.Error (norm2 norm_coords exact_bound)
open Blade (source_spec source_cancel)
open Blade.Joint (inverse ContinuousAtPoints)
open Development (to_dist from_dist)
open Deform (Allowed total place Gap)
variable {ι α : Type} [Fintype α] {K : Set (Set α)} {q : α → Point}

private theorem norm_sq (P Q : Point) : norm2 (P-Q) = sqDist P Q := norm_coords _

private theorem d2 (A B : Point) : dist A B ^ 2 ≤ sqDist A B := by
  rw [← norm_sq]
  exact (pow_le_pow_left₀ dist_nonneg (to_dist (exact_bound _)) _).trans_eq
    (Real.sq_sqrt (Spine.sq_ge _))

private theorem d1 (A B : Point) : sqDist A B ≤ (2*dist A B)^2 := by
  rw [← norm_sq]
  exact (from_dist (le_rfl : dist A B ≤ _)).bound

def positions (S t : ℝ) (q : α → Point) (u : ℝ) (x : α) := Dock.last S t (q x) u

theorem sweep_gap (h : 0 < S) (k : 0 < t) (b : covered S t K q)
    (l : 0 < d) (a : Gap K q d) (z : Gap K (positions S t q 2) d)
    (v : u ∈ Icc (0:ℝ) 2) : Gap K (positions S t q u) (d/3) := by
  intro m n s y e f g
  have r := a m n s y e f g
  have w := z m n s y e f g
  obtain ⟨p₁,j⟩ := sum_motion h k b s f
  obtain ⟨p₂,o⟩ := sum_motion h k b y g
  unfold positions at w ⊢
  rw [j,o] at w ⊢
  have z₁ := (pow_le_pow_left₀ l.le r 2).trans (d2 _ _)
  have z₂ := (pow_le_pow_left₀ l.le w 2).trans (d2 _ _)
  have z₃ := (le_min z₁ z₂).trans (compare h k v p₁ p₂)
  have z₄ := z₃.trans (mul_le_mul_of_nonneg_left (d1 _ _) (by norm_num))
  apply le_of_sq_le_sq _ dist_nonneg
  linarith only [z₄,sq_nonneg d]

variable (E : Placement)

def world (S t : ℝ) (q : α → Point) (u : ℝ) := E.f ∘ positions S t q u

theorem world_gap (h : 0 < S) (k : 0 < t) (b : covered S t K q)
    (l : 0 < d) (a : Gap K q d) (z : Gap K (positions S t q 2) d)
    (v : u ∈ Icc (0:ℝ) 2) : Gap K (world E S t q u) (d/6) := by
  rw [show d/6=d/3/2 by ring]
  apply Development.Frame.gap (inverse E)
  have f : (inverse E).f ∘ world E S t q u = positions S t q u :=
    funext fun i => source_cancel _ _
  rw [f]
  exact sweep_gap h k b l a z v

def carry (S t : ℝ) (l : Layer) (u : ℝ) :=
  Attach.compose E (Attach.compose (pose S t l u) (inverse E))

theorem carry_cont (h : 0 < S) (t : ℝ) (l : Layer) :
    ContinuousAtPoints (carry E S t l) := fun P =>
  E.cont.comp (pose_cont h t l ((inverse E).f P))

theorem carry_zero (S t : ℝ) (l : Layer) (P : Point) : (carry E S t l 0).f P = P := by
  change E.f ((pose S t l 0).f ((inverse E).f P)) = _
  rw [pose_zero]
  exact source_spec _ _

theorem carry_at (h : 0 < S) (k : 0 < t) {l : Layer} {P : Point}
    (v : fits S t l P) (u : ℝ) :
    (carry E S t l u).f (E.f P) = E.f (Dock.last S t P u) := by
  change E.f ((pose S t l u).f (Blade.source E (E.f P))) = _
  rw [source_cancel,at_point h k v]

theorem finishes (k : 0 < t) {P : Point} (a : allowed S t P) :
    (Dock.last S t P 2).2.1 = 0 := by
  rcases a with a|a
  · rwa [Dock.fixed a]
  exact (Dock.endpoints k (Or.inr a)).2

#print axioms world_gap
#print axioms carry_cont
end TriangleTree.Book.BridgeMotion
