import SolverSampleLayoutMark

noncomputable section
namespace TriangleTree.Book.Clear.Order
open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open SaddleKin (V Side coords)
open SaddleMount Crossing FanSample Deck Attach Balance.Zigzag
open scoped Classical
set_option maxHeartbeats 440000
set_option synthInstance.maxSize 512

namespace Layout
variable {n : ℕ} {d : Side}
variable {p q a b c : V} {x y z : ℝ} {i j k : ℕ} {v : ℕ → V}
open SaddleShell (mix3)

structure Fractions (n : ℕ) (t : ℕ → ℝ) : Prop where
  low : ∀ i, i ≤ 2*n+2 → 0 ≤ t i
  high : ∀ i, i ≤ 2*n+2 → t i < 1
  rise : ∀ j, j ≤ n → t (2*j) < t (2*j+1)
  inward : ∀ i, 0 < i → i ≤ 2*n+2 → 0 < t i
  zero : t 0 = 0

def line (v : ℕ → V) (t : ℕ → ℝ) (i : ℕ) := mark v (i/2) (t i)

variable {t : ℕ → ℝ} (h : Original d n v) (s : Fractions n t)

include s in
theorem at_start (v : ℕ → V) : line v t 0 = v 0 := by
  simp only [line,mark,s.zero,end0,Nat.zero_div]

include s in
theorem rises (p : i < j) (u : j ≤ 2*n+2) (e : i/2 = j/2) :
    t i < t j := by
  have a : i = 2*(i/2) := by omega
  have b : j = 2*(i/2)+1 := by omega
  have r := s.rise (i/2) (by omega)
  rw [← b,← a] at r
  exact r

include h s

theorem sorted (p : i < j) (q : j < k) (u : k ≤ 2*n+2) :
    det d (line v t i) (line v t j) (line v t k) < 0 := by
  apply ordered h (by omega : i/2 ≤ j/2) (by omega : j/2 ≤ k/2) (by omega)
    (s.low i (by omega)) (s.high i (by omega)) (s.low j (by omega)) (s.high j (by omega))
    (s.low k u) (s.high k u)
  · intro e
    exact ⟨rises s p (by omega) e,by omega,fun _ => s.inward k (by omega) u⟩
  intro e
  exact ⟨rises s q u e,by omega⟩

theorem across (p : i < 2*n) (q : 2*n ≤ j) (u : j ≤ 2*n+2) :
    det d (line v t i) (v n) (line v t j) < 0 := by
  have a : mark v n 0 = v n := end0 _ _
  rw [← a]
  apply ordered h (by omega : i/2 ≤ n) (by omega : n ≤ j/2) (by omega)
    (s.low i (by omega)) (s.high i (by omega)) le_rfl zero_lt_one
    (s.low j u) (s.high j u)
  · intro e; omega
  exact fun _ => ⟨s.inward _ (by have := h.pos; omega) u,le_rfl⟩

theorem prior (p : i < j) (u : j < 2*n) :
    det d (line v t i) (line v t j) (v n) ≤ 0 := by
  unfold line mark
  rcases (show i/2 ≤ j/2 by omega).eq_or_lt with e|e
  · rw [e,pair]
    exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (rises s p (by omega) e).le)
      (h.closed (Nat.le_succ _) (by omega) (by omega))
  rw [affineA,affineB,affineB]
  apply weak (s.low i (by omega)) (s.high i (by omega)).le
  all_goals apply weak (s.low j (by omega)) (s.high j (by omega)).le
  all_goals apply h.closed <;> omega

theorem later (p : 2*n ≤ j) (q : j < k) (u : k ≤ 2*n+2) :
    det d (v n) (line v t j) (line v t k) ≤ 0 := by
  unfold line mark
  rcases (show j/2 ≤ k/2 by omega).eq_or_lt with e|e
  · rw [e,cycle,cycle,pair,cycle]
    exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (rises s q u e).le)
      (h.closed (by omega) (Nat.le_succ _) (by omega))
  rw [affineB,affine,affine]
  apply weak (s.low j (by omega)) (s.high j (by omega)).le
  all_goals apply weak (s.low k u) (s.high k u).le
  all_goals apply h.closed <;> omega

#print axioms sorted
#print axioms across
end Layout
end TriangleTree.Book.Clear.Order
