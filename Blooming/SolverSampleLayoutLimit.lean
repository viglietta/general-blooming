import SolverSampleLayoutLip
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

open Comparisons Comparisons.Wing
open FanSample.Clip (Interval)
variable {I : SingleCut.Instance n} {r δ : ℝ}
    {S : Space r (Fintype.card (A I))} {T : Space r (Fintype.card (B I))}
    {w : |δ| ≤ 3} {s : Interval} {l : A I → Interval} {t : B I → Interval} {u : ℕ → Pt}

namespace Axis
open SaddleKin (dot sub Q)
variable {a c p : V} {i : ℕ}

theorem above {q v : V} {k : ℝ}
    (f : Pt → ℝ) (x : Pt)
    (s : ∀ y, f (coords y) = depth a c y) (u : k ≤ depth a c v)
    (g : x = coords q) (e : q = v) : k ≤ f x := by
  rw [g,e,s]
  exact u

theorem compare_left {k : ℝ} (f : Pt → ℝ) (u : ℕ → Pt) (N : ℕ)
    (h : 0 < k) (v : ∀ i < 2*N, 4*k < f (u i))
    (z : k < f (u (2*N))) (x : k ≤ f (u (upper .left N)))
    (y : k ≤ f (u (upper .left N+1))) (w : k ≤ f (u (2*N+3)))
    (l : i < 2*N+4) : k ≤ f (u i) := by
  rcases lt_or_ge i (2*N) with p|p
  · exact (le_mul_of_one_le_left h.le (by norm_num : (1:ℝ)≤4)).trans (v i p).le
  obtain e|e|e|e : i = 2*N ∨ i = upper .left N ∨
      i = upper .left N+1 ∨ i = 2*N+3 := by simp only [upper]; omega
  · rw [e]; exact z.le
  · rw [e]; exact x
  · rw [e]; exact y
  rw [e]; exact w

theorem compare_right {k : ℝ} (f : Pt → ℝ) (u : ℕ → Pt) (N : ℕ)
    (h : 0 < k) (v : ∀ i < 2*N, 4*k < f (u i))
    (x : k ≤ f (u (upper .right N))) (y : k ≤ f (u (upper .right N+1)))
    (l : i < 2*N+2) : k ≤ f (u i) := by
  rcases lt_or_ge i (2*N) with p|p
  · exact (le_mul_of_one_le_left h.le (by norm_num : (1:ℝ)≤4)).trans (v i p).le
  obtain e|e : i = upper .right N ∨ i = upper .right N+1 := by simp only [upper]; omega
  · rw [e]; exact x
  rw [e]; exact y

variable (I : SingleCut.Instance n) (S : Space r (Fintype.card (A I)))
    (T : Space r (Fintype.card (B I)))
set_option maxRecDepth 4096
set_option maxHeartbeats 145000

theorem lower {x : Pt} (h : x = coords (rim I S T (cutSpine S.toSmall).l)) :
    margin I S T ≤ value I S T x := by
  have p : margin I S T ≤ depth (footL I S) (footR I T)
      (trim (footL I S) (footR I T) (r^200)) := (ends (binding I S T)).1.ge
  with_reducible
    exact above _ x (value_coords I S T) p h (rim_l I S T)

theorem higher {x : Pt} (h : x = coords (rim I S T (cutSpine S.toSmall).u)) :
    margin I S T ≤ value I S T x := by
  have p : margin I S T ≤ depth (footL I S) (footR I T)
      (trim (footL I S) (footR I T) (1-r^200)) := (ends (binding I S T)).2.le
  with_reducible
    exact above _ x (value_coords I S T) p h (rim_u I S T)

#print axioms lower
#print axioms higher
end Axis
end Layout
end TriangleTree.Book.Clear.Order
