import SolverSampleLayoutMarks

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

set_option maxRecDepth 4096

def tiny (h : Pair.Small r) (k : ℕ) : Interval where
  l := if k = 0 then 0 else r^143
  u := 1-r^143
  low := by split; exact le_rfl; exact (pow_pos h.pos _).le
  lt := by split <;> linarith only [h.drop 143 0,pow_pos h.pos 143]
  high := sub_le_self _ (pow_pos h.pos _).le

def cutSpine (h : Pair.Small r) : Interval where
  l := r^200
  u := 1-r^200
  low := (pow_pos h.pos _).le
  lt := by linarith only [h.drop 200 0,pow_pos h.pos 200]
  high := sub_le_self _ (pow_pos h.pos _).le

theorem tiny_first (h : Pair.Small r) (k : ℕ) : (tiny h k).l = 0 ↔ k = 0 := by
  by_cases z : k = 0
  · simp [tiny,z]
  simp [tiny,z,h.pos.ne']

theorem tiny_bounds (h : Pair.Small r) (k : ℕ) :
    (tiny h k).l ≤ r^142 ∧ 1-(tiny h k).u ≤ r^142 ∧ (tiny h k).u < 1 := by
  have b : r^143 ≤ r^142 := h.mono (by decide)
  simp only [tiny,sub_sub_cancel]
  refine ⟨?_,b,sub_lt_self _ (pow_pos h.pos _)⟩
  split
  · exact (pow_pos h.pos _).le
  exact b

theorem spine_bounds (h : Pair.Small r) :
    (cutSpine h).l ≤ r^142 ∧ 1-(cutSpine h).u ≤ r^142 ∧
    0 < (cutSpine h).l ∧ (cutSpine h).u < 1 := by
  have b : r^200 ≤ r^142 := h.mono (by decide)
  exact ⟨b,by rw [cutSpine]; simp only [sub_sub_cancel]; exact b,
    pow_pos h.pos _,sub_lt_self _ (pow_pos h.pos _)⟩

section
variable (I : SingleCut.Instance n) (S : Space r (Fintype.card (A I)))
    (T : Space r (Fintype.card (B I)))

def clipL (i : A I) := tiny S.toSmall (orderL I i).val
def clipR (j : B I) := flip (tiny T.toSmall (orderR I j).val)

theorem clipR_bounds (j : B I) :
    (clipR I T j).l ≤ r^142 ∧ 1-(clipR I T j).u ≤ r^142 ∧ 0 < (clipR I T j).l := by
  obtain ⟨a,b,c⟩ := tiny_bounds T.toSmall (orderR I j).val
  simp only [clipR,flip,sub_sub_cancel]
  exact ⟨b,a,sub_pos.mpr c⟩

theorem chosen_left :
    Fractions (Fintype.card (A I))
      (fractions (orderL I) (clipL I S) (cutSpine S.toSmall) (cutSpine S.toSmall).l) := by
  obtain ⟨_,_,a,b⟩ := spine_bounds S.toSmall
  exact pack _ _ _ _ (long_chain (leftChain (K:=I) S))
    (fun _ => tiny_first _ _) (fun _ => (tiny_bounds _ _).2.2)
    a b a ((cutSpine S.toSmall).lt.trans b)

theorem chosen_right :
    Fractions (Fintype.card (B I))
      (fractions (orderR I) (fun i => flip (clipR I T i)) (flip (cutSpine T.toSmall))
        (cutSpine T.toSmall).l) := by
  obtain ⟨_,_,a,b⟩ := spine_bounds T.toSmall
  refine flipped _ _ _ (long_chain (rightChain (K:=I) T)) ?_
    (fun i => (clipR_bounds I T i).2.2) a b
  intro i
  simp only [clipR,flip,sub_eq_self,tiny_first]

end

#print axioms chosen_left
#print axioms chosen_right
end Layout
end TriangleTree.Book.Clear.Order
