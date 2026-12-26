import SolverSampleLayoutBridge
import SolverSampleLayoutEnd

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

def endMark (v : ℕ → V) (t : ℕ → ℝ) (g : ℝ) (n : ℕ) :=
  bridge (line v t (2*n+1)) (v (n+1)) (v 0) g

def right (v : ℕ → V) (t : ℕ → ℝ) (g : ℝ) (n i : ℕ) :=
  if i ≤ 2*n+1 then line v t i else endMark v t g n (decide (i = 2*n+3))

variable {t : ℕ → ℝ} {g : ℝ} (h : Original d n v) (s : Fractions n t) (l : 0 < g) (u : g < 1)
include h s l u

theorem toward_end (p : i < j) (e : j ≤ 2*n+1) (f : Bool) :
    det d (line v t i) (line v t j) (endMark v t g n f) < 0 := by
  have a := spine_sign h s p e
  have b := far_sign h s p e
  have c := wrap_sign h s p e
  refine one_bridge f l u a.1 b.1 c.1 ?_
  rcases (Nat.zero_le i).eq_or_lt with rfl|r
  · exact .inr (.inl (b.2 (by have := h.pos; omega)))
  exact .inr (.inr (c.2 r))

theorem between_ends (e : i ≤ 2*n+1) :
    det d (line v t i) (endMark v t g n false) (endMark v t g n true) < 0 := by
  rcases e.eq_or_lt with rfl|e
  · have w := along_spine h s (Nat.succ_pos _) (le_refl (2*n+1))
    exact two_bridge l u (dup _ _ _).le (dup _ _ _).le w.le (.inr (.inr w))
  have a := far_sign h s e le_rfl
  have b := wrap_sign h s e le_rfl
  rcases (Nat.zero_le i).eq_or_lt with rfl|r
  · have c : det d (line v t 0) (v (n+1)) (v 0) = 0 := by
      rw [at_start s,cycle,dup]
    exact two_bridge l u a.1 b.1 c.le (.inl (a.2 (by have := h.pos; omega)))
  have w := along_spine h s r e.le
  exact two_bridge l u a.1 b.1 w.le (.inr (.inr w))

theorem right_sorted (p : i < j) (q : j < k) (w : k < 2*n+4) :
    det d (right v t g n i) (right v t g n j) (right v t g n k) < 0 := by
  have a : i ≤ 2*n+1 := by omega
  unfold right
  rw [ite_eq_left a]
  rcases le_or_gt j (2*n+1) with b|b
  · rw [ite_eq_left b]
    rcases le_or_gt k (2*n+1) with c|c
    · rw [ite_eq_left c]
      exact sorted h s p q (by omega)
    rw [ite_eq_right c.not_ge]
    exact toward_end h s l u p b _
  have e : k = 2*n+3 := by omega
  have f : j ≠ 2*n+3 := by omega
  rw [ite_eq_right b.not_ge,ite_eq_right (b.trans q).not_ge,decide_eq_false f,decide_eq_true e]
  exact between_ends h s l u a

#print axioms right_sorted
end Layout
end TriangleTree.Book.Clear.Order
