import SolverSampleZero
import SolverBookBackbone

noncomputable section
namespace TriangleTree.FanSample
open SaddleKin Crossing
open scoped Classical
set_option maxHeartbeats 420000
set_option synthInstance.maxSize 512

open FreeNet.Distributed.Twelve
open Book.Attach
variable {r : ℝ} {m n i u N : ℕ} {P R : V}
    {E : Type} [Fintype E] (G : Incidence E n) (S : Space r n) (T : Space r N)
    (d : Side) (h : i < n) (L : FanSample.Strip u) (ok : ∀ j, Fits (L.profile j))
    (cap : ∀ j, L.station j < N) (len : m+1 = 2*u)

namespace Junction

def opposite (d : Side) : Side := match d with
  | .left => .right
  | .right => .left

def outside (C : Balance.Chain n) (d : Side) (r : ℝ) (i : ℕ) (P : V) :=
  Front.depth r P = 0 ∧ d.X P ≤ C.atTime i (countAt d r P)

theorem vertex_le (C : Balance.Chain n) (h : i < n) {k : ℕ} (e : k ≤ n) :
    C.place k ≤ C.atTime i (C.time k) := by
  rcases lt_trichotomy k i with l|l|l
  · rw [← C.touches e]
    exact (C.later l h (C.increasing (Nat.lt_succ_self _) (by omega))).le
  · rw [l,C.touches h.le]
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
  rw [← C.meets (i:=k) e]
  rcases (Nat.le_of_lt_succ l).eq_or_lt with a|a
  · rw [a]
  exact (C.earlier a e (C.increasing (Nat.lt_succ_self k) e)).le

theorem own (C : Balance.Chain n) (s : SaddleMount.Pair.Small r) (h : i < n)
    {k : ℕ} (e : k ≤ n) : outside C d r i (vertex C d r k) := by
  refine ⟨vertex_on _ _ _ _,?_⟩
  have x : d.X (vertex C d r k) = C.place k := by cases d <;> rfl
  rw [x,countAt,vertex,transverse,neg_mul,travel_scaled s,neg_neg]
  exact vertex_le C h e

variable {F : Type} [Fintype F] (A : Incidence F N)
include h
theorem across {k : ℕ} (e : k ≤ N) (p : 0 < N) :
    outside (track G S d) d r i (vertex (track A T (opposite d)) (opposite d) r k) := by
  let C := track G S d
  let D := track A T (opposite d)
  let W := vertex D (opposite d) r k
  have b : -(6/r) ≤ D.place k := by
    rcases e.eq_or_lt with a|a
    · rw [a]
      exact (abs_le.mp (far_end A T (sign (opposite d)) p)).1
    exact place_low A T (sign (opposite d)) a (.inl rfl)
  have u : -(6/r) ≤ C.place i := place_low G S (sign d) h (.inl rfl)
  have v := (reach_large S.toSmall).2.1
  have m := reach_pos S.pos
  have y : d.Y W = D.place k := by cases d <;> rfl
  have x : d.X W = -Book.Attach.reach r * D.time k := by cases d <;> rfl
  have a : countAt d r W ≤ C.time i := by
    rw [countAt,y]
    have g := mul_le_mul_of_nonneg_left b (pow_pos S.pos 40).le
    rw [show r^40 * -(6/r) = -(6*r^39) by have := S.pos; field_simp] at g
    linarith only [g,S.drop 39 0,(times C h.le).1]
  have j : C.place i ≤ C.atTime i (countAt d r W) := by
    rw [← C.touches h.le,Balance.Chain.atTime,Balance.Chain.atTime]
    exact sub_le_sub_left (mul_le_mul_of_nonneg_left a (C.slope_bounds h).1) _
  refine ⟨vertex_on _ _ _ _,?_⟩
  change d.X W ≤ C.atTime i (countAt d r W)
  rw [x]
  linarith only [u,v,m,j,mul_le_mul_of_nonneg_left (times D e).1 m.le]

#print axioms own
#print axioms across
end Junction

end TriangleTree.FanSample
