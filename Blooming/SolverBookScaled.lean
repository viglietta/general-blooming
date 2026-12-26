import SolverBookRanks
import SolverWingBarrier

noncomputable section
namespace TriangleTree.Book.Attach
open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open SaddleMount.AcyclicStress Finset
open scoped Classical
set_option maxHeartbeats 360000
set_option synthInstance.maxSize 512

open Balance.Zigzag

variable {n : ℕ} {X : Type} (e : X ≃ Fin n) {r s : ℝ}

def doubled (r s : ℝ) (i : X) := 2 * interceptAt r s (e i).val

theorem spread (S : Space r n) (a : s*s = 1) (i j : X) (h : e i < e j) :
    doubled e r s i + 1 ≤ doubled e r s j := by
  have t : ((e i).val:ℝ)+1 ≤ (e j).val := by exact_mod_cast (show (e i).val < (e j).val from h)
  unfold doubled
  linarith only [t,abs_le.mp (S.aim a (e i).isLt),abs_le.mp (S.aim a (e j).isLt)]

variable [DecidableEq X] {E : Type} [Fintype E] (G : Incidence E n)
    (S : Space r n) (a : s*s = 1)

def lever (C : Balance.Chain n) (j : Cut n) (i : X) :=
  if i ∈ pull e (whole j) then C.intercept (start j) (stop j) - C.line (e i).val else 0

theorem double_mean (H : Balance.Stations X)
    (w : ∀ i, H.w i = mass G.p G.rank (e i).val)
    (t : ∀ i, H.atX i = doubled e r s i) (j : Cut n) :
    H.mean (pull e (whole j)) = 2 * (G.track S a).intercept (start j) (stop j) := by
  rw [chord_mean e]
  simp only [Balance.Stations.mean,Balance.Stations.mass,station,w,t,doubled]
  rw [← mul_div_assoc,mul_sum]
  congr 1
  exact sum_congr rfl fun i _ => mul_left_comm _ _ _

theorem double_axis [Fintype X] (H : Balance.Stations X)
    (w : ∀ i, H.w i = mass G.p G.rank (e i).val)
    (t : ∀ i, H.atX i = doubled e r s i)
    (g : ∀ i j, e i < e j → H.atX i + 1 ≤ H.atX j) (j : Cut n) (i : X) :
    (build e H g).wing.axis j i = 2 * lever e (G.track S a) j i := by
  change H.axis (pull e (whole j)) i = _
  rw [Balance.Stations.axis,lever,double_mean e G S a H w t,t,doubled]
  split
  · rw [mul_sub]; rfl
  exact (mul_zero _).symm

#print axioms spread
#print axioms double_axis
end TriangleTree.Book.Attach
