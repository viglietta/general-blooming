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

variable {t : ℕ → ℝ} (h : Original d n v) (s : Fractions n t)
include h s

theorem far_sign (p : i < j) (u : j ≤ 2*n+1) :
    det d (line v t i) (line v t j) (v (n+1)) ≤ 0 ∧
    (i < 2*n → det d (line v t i) (line v t j) (v (n+1)) < 0) := by
  have w : j/2 ≤ n := by omega
  have r := s.low i (by omega)
  have g := s.low j (by omega)
  have q := s.high i (by omega)
  have l := s.high j (by omega)
  unfold line mark
  rcases (show i/2 ≤ j/2 by omega).eq_or_lt with e|e
  · rw [e,pair]
    have a := sub_pos.mpr (rises s p (by omega) e)
    exact ⟨mul_nonpos_of_nonneg_of_nonpos a.le
      (h.closed (Nat.le_succ _) (by omega) (by omega)), fun _ =>
        mul_neg_of_pos_of_neg a (h.edge (Nat.lt_succ_self _) (by omega) le_rfl)⟩
  rw [affineA,affineB,affineB]
  constructor
  · refine weak r q.le (weak g l.le ?_ ?_) (weak g l.le ?_ ?_)
    all_goals apply h.closed <;> omega
  intro _
  refine strong r q (strong g l (h.edge e (by omega) le_rfl) ?_) (weak g l.le ?_ ?_)
  all_goals apply h.closed <;> omega

theorem along_spine (p : 0 < i) (u : i ≤ 2*n+1) :
    det d (line v t i) (v (n+1)) (v 0) < 0 := by
  unfold line mark
  rw [cycle,affineB]
  have a := s.inward i p (by omega)
  have b := s.high i (by omega)
  rcases (Nat.zero_le (i/2)).eq_or_lt with e|e
  · rw [← e]
    have := h.pos
    exact strong' a b.le (dup _ _ _).le (h.edge (by omega) (by omega) le_rfl)
  exact strong a.le b (h.edge e (by omega) le_rfl) (h.closed (by omega) (by omega) (by omega))

theorem wrap_sign (p : i < j) (u : j ≤ 2*n+1) :
    det d (line v t i) (line v t j) (v 0) ≤ 0 ∧
    (0 < i → det d (line v t i) (line v t j) (v 0) < 0) := by
  rw [cycle,← at_start s v]
  rcases (Nat.zero_le i).eq_or_lt with e|e
  · subst i; exact ⟨(dup _ _ _).le,fun a => (lt_irrefl _ a).elim⟩
  have a := sorted h s e p (by omega)
  exact ⟨a.le,fun _ => a⟩

theorem spine_sign (p : i < j) (u : j ≤ 2*n+1) :
    det d (line v t i) (line v t j) (line v t (2*n+1)) ≤ 0 ∧
    (j < 2*n+1 → det d (line v t i) (line v t j) (line v t (2*n+1)) < 0) := by
  rcases u.eq_or_lt with rfl|g
  · exact ⟨(dup' _ _ _).le,fun a => (lt_irrefl _ a).elim⟩
  have a := sorted h s p g (by omega)
  exact ⟨a.le,fun _ => a⟩

#print axioms far_sign
#print axioms along_spine
end Layout
end TriangleTree.Book.Clear.Order
