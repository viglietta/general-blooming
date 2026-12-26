import SolverSampleLayoutLine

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

def bevel (v : ℕ → V) (t : ℕ → ℝ) (n : ℕ) :=
  trim (trim (line v t (2*n-1)) (line v t (2*n)) (1/2)) (v n) (1/4)

def left (v : ℕ → V) (t : ℕ → ℝ) (n i : ℕ) :=
  if i < 2*n then line v t i else if i = 2*n then bevel v t n else line v t (i-1)

variable {t : ℕ → ℝ} (h : Original d n v) (s : Fractions n t)
include h s

theorem before_bevel (p : i < j) (q : j < 2*n) :
    det d (line v t i) (line v t j) (bevel v t n) < 0 := by
  have e : det d (line v t i) (line v t j) (line v t (2*n-1)) ≤ 0 := by
    rcases (show j ≤ 2*n-1 by omega).eq_or_lt with rfl|k
    · exact (dup' _ _ _).le
    exact (sorted h s p k (by omega)).le
  rw [bevel,affine,affine]
  exact strong (by norm_num) (by norm_num)
    (strong' (by norm_num) (by norm_num) e (sorted h s p q (by omega))) (prior h s p q)

theorem after_bevel (p : 2*n ≤ j) (q : j < k) (u : k ≤ 2*n+2) :
    det d (bevel v t n) (line v t j) (line v t k) < 0 := by
  have e : det d (line v t (2*n)) (line v t j) (line v t k) ≤ 0 := by
    rcases p.eq_or_lt with rfl|f
    · exact (dup _ _ _).le
    exact (sorted h s f q u).le
  have := h.pos
  rw [bevel,affineA,affineA]
  exact strong (by norm_num) (by norm_num)
    (strong (by norm_num) (by norm_num) (sorted h s (by omega) q u) e) (later h s p q u)

theorem across_bevel (p : i < 2*n) (q : 2*n ≤ j) (u : j ≤ 2*n+2) :
    det d (line v t i) (bevel v t n) (line v t j) < 0 := by
  have a : det d (line v t i) (line v t (2*n-1)) (line v t j) ≤ 0 := by
    rcases (show i ≤ 2*n-1 by omega).eq_or_lt with rfl|k
    · exact (dup _ _ _).le
    exact (sorted h s k (by omega) u).le
  have b : det d (line v t i) (line v t (2*n)) (line v t j) ≤ 0 := by
    rcases q.eq_or_lt with rfl|k
    · exact (dup' _ _ _).le
    exact (sorted h s p k u).le
  rw [bevel,affineB,affineB]
  exact strong' (by norm_num) (by norm_num)
    (weak (by norm_num) (by norm_num) a b) (across h s p q u)

theorem left_sorted (p : i < j) (q : j < k) (u : k < 2*n+4) :
    det d (left v t n i) (left v t n j) (left v t n k) < 0 := by
  unfold left
  rcases lt_trichotomy j (2*n) with a|a|a
  · rw [ite_eq_left (p.trans a),ite_eq_left a]
    rcases lt_trichotomy k (2*n) with b|b|b
    · rw [ite_eq_left b]
      exact sorted h s p q (by omega)
    · rw [ite_eq_right (not_lt_of_ge b.ge),ite_eq_left b]
      exact before_bevel h s p a
    rw [ite_eq_right b.not_gt,ite_eq_right b.ne']
    exact sorted h s p (by omega) (by omega)
  · subst j
    rw [ite_eq_left p,ite_eq_right (lt_irrefl _),ite_eq_left rfl,ite_eq_right q.not_gt,
      ite_eq_right q.ne']
    exact across_bevel h s p (by omega) (by omega)
  have g := a.trans q
  rw [ite_eq_right a.not_gt,ite_eq_right a.ne',ite_eq_right g.not_gt,ite_eq_right g.ne']
  rcases lt_trichotomy i (2*n) with b|b|b
  · rw [ite_eq_left b]
    exact sorted h s (by omega) (by omega) (by omega)
  · rw [ite_eq_right (not_lt_of_ge b.ge),ite_eq_left b]
    exact after_bevel h s (by omega) (by omega) (by omega)
  rw [ite_eq_right b.not_gt,ite_eq_right b.ne']
  exact sorted h s (by omega) (by omega) (by omega)

#print axioms left_sorted
end Layout
end TriangleTree.Book.Clear.Order
