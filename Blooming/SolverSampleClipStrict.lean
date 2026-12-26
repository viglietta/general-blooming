import SolverSampleClipOrder

noncomputable section
namespace TriangleTree.Book.Clear
open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open SaddleKin (V Side coords)
open SaddleMount
open Crossing FanSample
open scoped Classical
set_option maxHeartbeats 500000
set_option synthInstance.maxSize 512

open Comparisons Comparisons.Wing
variable {n : ℕ} {I : SingleCut.Instance n} {r δ : ℝ}
    {S : Space r (Fintype.card (A I))} {T : Space r (Fintype.card (B I))}
    {v : Blade I → ℝ} {P Q : V}

open Deck
namespace Order

variable {m : ℕ} (d : Side) (u : Fin m → Pt)
    {a b c i : Fin m}

def Edges := ∀ i j k : Fin m, j.val = i.val + 1 → k ≠ i → k ≠ j → turn d u i j (u k) < 0

theorem area_identity (a b c p q : V) :
    det d q p a * det d b c p - det d q p b * det d a c p +
      det d q p c * det d a b p = 0 := by
  cases d <;> simp only [det,Side.base,Attach.projected,SaddleKin.cross,SaddleKin.sub] <;> ring

theorem extend (e : Edges d u) (l : a < b) (g : b < c) (k : c < i)
    (f : turn d u a b (u i) < 0) (h : turn d u b c (u i) < 0) :
    turn d u a c (u i) < 0 := by
  let j : Fin m := ⟨i.val-1,by have := i.isLt; omega⟩
  have q : i.val = j.val+1 := by simp only [j]; omega
  have r : c ≤ j := by omega
  have x := e j i a q ((l.trans g).trans_le r).ne (l.trans (g.trans k)).ne
  have y := e j i b q (g.trans_le r).ne (g.trans k).ne
  have z : turn d u j i (u c) ≤ 0 := by
    rcases r.eq_or_lt with v|v
    · rw [v]; exact (zeroA d u).le
    exact (e j i c q v.ne k.ne).le
  by_contra! bad
  have U := mul_pos_of_neg_of_neg x h
  have W := mul_nonpos_of_nonpos_of_nonneg y.le bad
  have Z := mul_nonneg_of_nonpos_of_nonpos z f.le

  have t := area_identity d (SaddleKin.point (u a)) (SaddleKin.point (u b))
    (SaddleKin.point (u c)) (SaddleKin.point (u i)) (SaddleKin.point (u j))
  unfold turn at U W Z
  linarith only [U,W,Z,t]

theorem all (e : Edges d u) : strict d u := by
  intro a b i l k
  generalize t : b.val = n
  induction n generalizing b with
  | zero => omega
  | succ n ih =>
    let j : Fin m := ⟨n,by have := b.isLt; omega⟩
    have q : a ≤ j := by simp only [Fin.le_def,j]; omega
    have f : j < b := by simp only [Fin.lt_def,j]; omega
    have h := e j b i t (f.trans k).ne' k.ne'
    rcases q.eq_or_lt with p|p
    · rw [p]; exact h
    exact extend d u e p f k (ih j p (f.trans k) rfl) h

#print axioms all
end Order
end TriangleTree.Book.Clear
