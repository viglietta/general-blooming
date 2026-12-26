import SolverSampleLayoutAffine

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

def mark (v : ℕ → V) (i : ℕ) (x : ℝ) := trim (v i) (v (i+1)) x

variable (h : Original d n v)
include h

theorem three (l : i < j) (m : j < k) (g : k ≤ n+1)
    (a : 0 ≤ x) (b : x < 1) (c : 0 ≤ y) (e : y < 1) (f : 0 ≤ z) (w : z < 1) :
    det d (mark v i x) (mark v j y) (mark v k z) < 0 := by
  unfold mark
  rw [affineA,affineB,affineB,affine,affine,affine,affine]
  refine strong a b (strong c e (strong f w (h.edge l m g) ?_) (weak f w.le ?_ ?_))
    (weak c e.le (weak f w.le ?_ ?_) (weak f w.le ?_ ?_))
  all_goals apply h.closed <;> omega

theorem next (g : i ≤ n) :
    det d (v i) (v (i+1)) (v (i+2)) < 0 := by
  rcases g.eq_or_lt with rfl|g
  · rw [h.wrap,cycle]
    exact h.edge h.pos (Nat.lt_succ_self _) le_rfl
  exact h.edge (Nat.lt_succ_self _) (Nat.lt_succ_self _) (by omega)

theorem first_two (m : i < k) (g : k ≤ n+1) (a : x < y) (f : 0 ≤ z) (w : z < 1)
    (b : i+1 = k → 0 < z) :
    det d (mark v i x) (mark v i y) (mark v k z) < 0 := by
  unfold mark
  rw [pair,affine]
  apply mul_neg_of_pos_of_neg (sub_pos.mpr a)
  rcases (show i+1 ≤ k from m).eq_or_lt with e|e
  · subst k
    exact strong' (b rfl) w.le (dup' _ _ _).le (next h (by omega))
  exact strong f w (h.edge (Nat.lt_succ_self _) e g)
    (h.closed (Nat.le_succ _) (by omega) (by omega))

theorem last_two (l : i < j) (g : j ≤ n) (a : 0 ≤ x) (b : x < 1) (c : y < z) :
    det d (mark v i x) (mark v j y) (mark v j z) < 0 := by
  unfold mark
  rw [cycle,cycle,pair,affine]
  apply mul_neg_of_pos_of_neg (sub_pos.mpr c)
  rw [cycle,cycle d _ _ (v (i+1))]
  exact strong a b (h.edge l (Nat.lt_succ_self _) (by omega))
    (h.closed l (Nat.le_succ _) (by omega))

theorem ordered (l : i ≤ j) (m : j ≤ k) (g : k ≤ n+1)
    (a : 0 ≤ x) (b : x < 1) (c : 0 ≤ y) (e : y < 1) (f : 0 ≤ z) (w : z < 1)
    (r : i = j → x < y ∧ j < k ∧ (j+1 = k → 0 < z))
    (s : j = k → y < z ∧ j ≤ n) :
    det d (mark v i x) (mark v j y) (mark v k z) < 0 := by
  rcases l.eq_or_lt with rfl|p
  · obtain ⟨u,t,o⟩ := r rfl
    exact first_two h t g u f w o
  rcases m.eq_or_lt with rfl|q
  · exact last_two h p (s rfl).2 a b (s rfl).1
  exact three h p q g a b c e f w

#print axioms ordered
end Layout
end TriangleTree.Book.Clear.Order
