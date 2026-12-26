import SolverSampleClipBook
import SolverWingIncidence
import SolverSamplePages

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

def upper (d : Side) (n : ℕ) := match d with
  | .left => 2*n+1
  | .right => 2*n

def rep (d : Side) (n i : ℕ) := if i < n then 2*i else upper d n

theorem limits (d : Side) (n : ℕ) : 2*n ≤ upper d n ∧ upper d n ≤ 2*n+1 := by
  cases d <;> simp [upper]

theorem first (d : Side) (h : 0 < n) : rep d n 0 = 0 := by simp [rep,h]
theorem last (d : Side) (n : ℕ) : rep d n n = upper d n := by simp [rep]
theorem bound (d : Side) (n i : ℕ) : rep d n i ≤ upper d n := by
  have := limits d n
  unfold rep
  split <;> omega

theorem mono (d : Side) (n : ℕ) {i j : ℕ} (p : i ≤ j) : rep d n i ≤ rep d n j := by
  have := limits d n
  unfold rep
  split_ifs <;> omega

theorem inc (d : Side) {i j : ℕ} (p : i < j) (q : j ≤ n) : rep d n i < rep d n j := by
  have := limits d n
  unfold rep
  split_ifs <;> omega

structure Span where
  a : ℕ
  b : ℕ
  c : ℕ

def Span.Valid (n : ℕ) (x : Span) := x.a < x.b ∧ x.b < x.c ∧ x.c < 2*n+4

inductive Tile (d : Side) (n : ℕ) where
  | cap (i : ℕ) (lo : upper d n ≤ i) (hi : i ≤ 2*n+2)
  | wing (j : Cut n)
  | bar (i : Fin n)
  | lip (left : d = .left)

def indices : Tile d n → Span
  | .cap i _ _ => ⟨0,i,i+1⟩
  | .wing j => ⟨rep d n (start j), rep d n (tip j), rep d n (stop j)⟩
  | .bar i => ⟨2*i.val,2*i.val+1,rep d n (i.val+1)⟩
  | .lip _ => ⟨2*n-1,2*n,2*n+1⟩

theorem valid (h : 0 < n) (x : Tile d n) : (indices x).Valid n := by
  have := limits d n
  cases x with
  | cap i lo hi => simp only [Span.Valid,indices]; omega
  | wing j =>
    obtain ⟨p,q,r⟩ := order j
    refine ⟨inc d p (q.le.trans r),inc d q r,?_⟩
    simp only [indices]
    have := bound d n (stop j)
    omega
  | bar i =>
    simp only [indices, Span.Valid]
    have b := bound d n (i.val+1)
    have : i.val < n := i.isLt
    unfold rep at *
    split_ifs at * <;> omega
  | lip _ => simp only [Span.Valid,indices]; omega

def Outside (x y : Span) :=
  (x.a ≤ y.a ∨ y.c ≤ x.a) ∧ (x.b ≤ y.a ∨ y.c ≤ x.b) ∧ (x.c ≤ y.a ∨ y.c ≤ x.c)

def Separate (x y : Tile d n) :=
  x = y ∨ Outside (indices x) (indices y) ∨ Outside (indices y) (indices x)

theorem Separate.symm {x y : Tile d n} (p : Separate x y) : Separate y x := by
  rcases p with p|p|p
  · exact .inl p.symm
  · exact .inr (.inr p)
  exact .inr (.inl p)

#print axioms valid
end Layout
end TriangleTree.Book.Clear.Order
