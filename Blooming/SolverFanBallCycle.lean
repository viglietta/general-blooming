import SolverFanBallDet

noncomputable section
namespace TriangleTree.Book.Jacket
open SaddleShell Set
open scoped Classical
set_option maxHeartbeats 340000
set_option maxRecDepth 4096

namespace Fill

structure Polygon (n : ℕ) where
  X : Fin (n+1) → Point
  L : Fin (n+1) → Point
  next : ∀ i : Fin (n+1), i ≠ i+1
  skip : ∀ i : Fin (n+1), i-1 ≠ i+1
  atLeft : ∀ i, test (L i) (X i) = 0
  atRight : ∀ i, test (L i) (X (i+1)) = 0
  strict : ∀ i j, j ≠ i → j ≠ i+1 → 0 < test (L i) (X j)

namespace Polygon
variable {n : ℕ} (Q : Polygon n) {i j k : Fin (n+1)} {P : Point}

def accepts (P : Point) := ∀ i, 0 ≤ test (Q.L i) P

theorem feasible (j : Fin (n+1)) : Q.accepts (Q.X j) := by
  intro i
  by_cases h : j = i
  · rw [h,Q.atLeft]
  by_cases a : j = i+1
  · rw [a,Q.atRight]
  exact (Q.strict i j h a).le

def pin (i : Fin (n+1)) := Q.L i + Q.L (i-1)

theorem on_pin (i : Fin (n+1)) : test (Q.pin i) (Q.X i) = 0 := by
  have p := Q.atRight (i-1)
  rw [sub_add_cancel] at p
  rw [pin,add_test,Q.atLeft,p,add_zero]

theorem away (h : i ≠ j) : 0 < test (Q.pin i) (Q.X j) := by
  rw [pin,add_test]
  by_cases k : j = i+1
  · apply add_pos_of_nonneg_of_pos (Q.feasible j i)
    rw [k]
    exact Q.strict _ _ (Q.skip i).symm (by rw [sub_add_cancel]; exact (Q.next i).symm)
  exact add_pos_of_pos_of_nonneg (Q.strict _ _ h.symm k) (Q.feasible j (i-1))

theorem distinct (a : i ≠ j) (b : j ≠ k) (c : i ≠ k) :
    det (Q.X i) (Q.X j) (Q.X k) ≠ 0 :=
  nonzero (Q.on_pin i) (Q.on_pin j) (Q.on_pin k)
    (Q.away a) (Q.away c) (Q.away a.symm) (Q.away b) (Q.away c.symm) (Q.away b.symm)

include Q in
theorem previous (i : Fin (n+1)) : i-1 ≠ i := by
  have e := Q.next (i-1)
  rwa [sub_add_cancel] at e

def sign := det (Q.X 0) (Q.X (0+1)) (Q.X (0-1))

theorem sign_ne : Q.sign ≠ 0 :=
  Q.distinct (Q.next 0) (Q.skip 0).symm (Q.previous 0).symm

theorem oriented (i : Fin (n+1)) (p : Q.accepts P) :
    0 ≤ Q.sign * det (Q.X i) (Q.X (i+1)) P := by
  induction i using Fin.induction generalizing P with
  | zero =>
    exact one_side (Q.atLeft 0) (Q.atRight 0)
      (Q.strict _ _ (Q.previous 0) (Q.skip 0)) (p 0) (mul_self_nonneg Q.sign)
  | succ i ih =>
    have k : i.succ = i.castSucc + 1 := by
      apply Fin.ext
      rw [Fin.val_add_one,ite_eq_right (Fin.castSucc_ne_last i)]
      rfl
    rw [k]
    apply one_side (Q.atLeft (i.castSucc+1)) (Q.atRight (i.castSucc+1))
      (Q.strict _ _ (Q.previous (i.castSucc+1)) (Q.skip (i.castSucc+1))) (p _)
    rw [add_sub_cancel_right,← cycle]
    exact ih (Q.feasible _)

#print axioms oriented
end Polygon
end Fill
end TriangleTree.Book.Jacket
