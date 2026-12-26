import SolverSampleLayoutScreen
import SolverBookSwing

noncomputable section
namespace TriangleTree.Book.Clear.Order
open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open SaddleKin (V Side coords)
open SaddleMount Crossing FanSample Deck Attach Balance.Zigzag
open scoped Classical
set_option maxHeartbeats 141000
set_option synthInstance.maxSize 512

namespace Layout
variable {n : ℕ} {d : Side}

open Comparisons Comparisons.Wing
open FanSample.Clip (Interval)
variable {r δ : ℝ} {w : |δ| ≤ 3}

namespace Axis
open SaddleKin (dot sub Q)
variable {a c p : V} {i : ℕ}

variable (I : SingleCut.Instance n) (S : Space r (Fintype.card (A I)))
    (T : Space r (Fintype.card (B I)))
    (m : Separated r (leftChain (K:=I) S))
set_option maxRecDepth 4096

theorem invariant (b : Backbone r a c) (θ : ℝ) (p : V) :
    depth a c ((swing a c θ).move p) = depth a c p := by
  have x := Clear.rigid b θ a p
  have y := Clear.rigid b θ c p
  rw [(Clear.fixed a c θ).1] at x
  rw [(Clear.fixed a c θ).2] at y
  generalize (swing a c θ).move p = q at *
  simp only [SaddleKin.sq,depth,dot,sub] at x y ⊢
  linarith only [x,y]

theorem signed_test (a c : V) (b : ℝ) :
    LinearTest (fun x => depth a c (SaddleKin.point x) - b) := by
  intro i j g x y
  have u := congrArg (· * (dot (sub a c) a-b)) g
  simp only [depth,dot,sub,SaddleKin.point,Prod.fst_add,Prod.snd_add,Prod.smul_fst,
    Prod.smul_snd,smul_eq_mul] at u ⊢
  linarith only [u]

theorem level_test (b : ℝ) : LinearTest (fun x => value I S T x - b) :=
  signed_test (footL I S) (footR I T) b

theorem front_hull {N : ℕ} {p : ℕ → Pt} {g : Pt → ℝ} {u : ℝ}
    {s : Set Pt} {z : Pt} (aff : LinearTest (fun x => g x-u))
    (lt : ∀ j < 2*N+4, u ≤ g (p j))
    (k : s ⊆ Set.range (corner p N))
    (h : z ∈ convexHull ℝ s) : u ≤ g z := by
  refine sub_nonneg.mp (nonneg aff ?_ h)
  intro x w
  obtain ⟨i,rfl⟩ := k w
  exact sub_nonneg.mpr (lt i.val i.isLt)

theorem rear_hull {N : ℕ} {p : ℕ → Pt} {g : Pt → ℝ} {u : ℝ}
    {s : Set Pt} {z : Pt} (aff : LinearTest (fun x => g x-u/2)) (pos : 0 < u)
    (lt : ∀ j < 2*N+2, u ≤ g (p j))
    (eq : g (p (2*N+2)) = u/2 ∧ g (p (2*N+3)) = u/2)
    (k : s ⊆ Set.range (corner p N))
    (h : z ∈ convexHull ℝ s) :
    u/2 ≤ g z ∧ (g z = u/2 → z ∈ convexHull ℝ {p (2*N+2),p (2*N+3)}) := by
  have l (x : Pt) (hx : x ∈ s) : 0 ≤ g x - u/2 ∧
      (g x - u/2 = 0 → x ∈ ({p (2*N+2),p (2*N+3)} : Set Pt)) := by
    obtain ⟨i,rfl⟩ := k hx
    unfold corner
    rcases lt_or_ge i.val (2*N+2) with v|v
    · have w := (half_lt_self pos).trans_le (lt _ v)
      exact ⟨sub_nonneg.mpr w.le,fun e => (w.ne' (sub_eq_zero.mp e)).elim⟩
    have := i.isLt
    rcases (show i.val = 2*N+2 ∨ i.val = 2*N+3 by omega) with a|a
    · rw [a]; exact ⟨sub_nonneg.mpr eq.1.ge,fun _ => .inl rfl⟩
    rw [a]; exact ⟨sub_nonneg.mpr eq.2.ge,fun _ => .inr rfl⟩
  have w := constrained aff l h
  exact ⟨sub_nonneg.mp w.1,fun e => convexHull_mono Set.inter_subset_right
    (w.2 (sub_eq_zero.mpr e))⟩

def bridgePins : Set Pt :=
  {(build I S T).right (2*Fintype.card (B I)+2),(build I S T).right (2*Fintype.card (B I)+3)}

def behind (z : Pt) := margin I S T /2 ≤ value I S T z ∧
  (value I S T z = margin I S T /2 → z ∈ convexHull ℝ (bridgePins I S T))

theorem shrink {x y : ℝ} {R : Prop} (a : 0 < x) (h : x ≤ y) :
    x/2 ≤ y ∧ (y = x/2 → R) := by
  have u := (half_lt_self a).trans_le h
  exact ⟨u.le,fun e => (u.ne' e).elim⟩

theorem behind_of_le {z : Pt} (h : margin I S T ≤ value I S T z) : behind I S T z := by
  unfold behind
  with_reducible exact shrink (positive I S T) h

theorem shrink4 {x y : ℝ} (a : 0 < x) (h : 4*x ≤ y) : x ≤ y := by linarith

theorem blade_margin {y : V} (h : 4*margin I S T ≤ depth (footL I S) (footR I T) y) :
    margin I S T ≤ value I S T (coords y) := by
  exact (shrink4 (positive I S T) h).trans_eq (value_coords I S T y).symm

include m in
theorem left_hull {f : Face} {z : Pt}
    (k : vertices f ⊆ Set.range (corner (build I S T).left (Fintype.card (A I))))
    (h : z ∈ convexHull ℝ (vertices f)) : margin I S T ≤ value I S T z := by
  with_reducible
    exact front_hull (g:=value I S T) (u:=margin I S T) (level_test I S T (margin I S T)) (fun _ v => left_bound I S T m v) k h

theorem right_hull {f : Face} {z : Pt}
    (k : vertices f ⊆ Set.range (corner (build I S T).right (Fintype.card (B I))))
    (h : z ∈ convexHull ℝ (vertices f)) : behind I S T z := by
  unfold behind bridgePins
  with_reducible
    exact rear_hull (g:=value I S T) (u:=margin I S T)
      (level_test I S T (margin I S T/2)) (positive I S T)
      (fun _ v => right_bound I S T v) (equal I S T) k h

#print axioms left_hull
#print axioms right_hull
#print axioms invariant
end Axis
end Layout
end TriangleTree.Book.Clear.Order
