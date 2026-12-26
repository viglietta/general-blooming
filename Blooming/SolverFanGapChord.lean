import SolverFanGapOrder
import SolverFanGapPoint

noncomputable section
namespace TriangleTree.Book.Jacket
open SaddleShell Set
open scoped Classical
set_option maxHeartbeats 340000
set_option maxRecDepth 4096

namespace Quilt
open FanSample.Deck (LinearTest constrained nonneg negative)
variable {α β : Type} {p : α → Point} {s t : Set α} {x y : Point}

namespace Chord
open Fill (det cycle swap)
variable {n : ℕ} (Q : Fill.Polygon n) {i j k : Fin (n+1)}

def side (i j : Fin (n+1)) (P : Point) := Q.sign * det (Q.X i) (Q.X j) P

theorem linear (i j : Fin (n+1)) : LinearTest (side Q i j) := by
  intro a b e P R
  let x := Q.X i
  let y := Q.X j
  change Q.sign * det x y (a • P+b • R) = a*(Q.sign*det x y P) + b*(Q.sign*det x y R)
  simp only [det,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  linear_combination -Q.sign*(x.1*y.2.1-x.2.1*y.1)*e

theorem zero_start (i j : Fin (n+1)) : side Q i j (Q.X i) = 0 := by simp [side,det]
theorem zero_end (i j : Fin (n+1)) : side Q i j (Q.X j) = 0 := by
  unfold side det
  ring

theorem on_left (h : i < j) (q : k ≤ i ∨ j ≤ k) :
    0 ≤ side Q i j (Q.X k) ∧ (side Q i j (Q.X k) = 0 → k = i ∨ k = j) := by
  by_cases a : k = i
  · rw [a,zero_start]; simp
  by_cases b : k = j
  · rw [b,zero_end]; simp
  have v : 0 < side Q i j (Q.X k) := by
    rcases q with l|r
    · rw [side,← cycle]
      exact Q.strict_order (lt_of_le_of_ne l a) h
    exact Q.strict_order h (lt_of_le_of_ne r (Ne.symm b))
  exact ⟨v.le,fun e => (v.ne' e).elim⟩

theorem on_right (l : i ≤ k) (r : k ≤ j) :
    side Q i j (Q.X k) ≤ 0 ∧ (side Q i j (Q.X k) = 0 → k = i ∨ k = j) := by
  by_cases a : k = i
  · rw [a,zero_start]; simp
  by_cases b : k = j
  · rw [b,zero_end]; simp
  have v : side Q i j (Q.X k) < 0 := by
    rw [side,cycle,swap,mul_neg,neg_lt_zero,← cycle]
    exact Q.strict_order (lt_of_le_of_ne l (Ne.symm a)) (lt_of_le_of_ne r b)
  exact ⟨v.le,fun e => (v.ne e).elim⟩

#print axioms on_left
#print axioms on_right
end Chord
end Quilt
end TriangleTree.Book.Jacket
