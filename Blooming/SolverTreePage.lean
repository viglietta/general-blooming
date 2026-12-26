import SolverTreeRooted
import SolverTreeSpan

namespace TriangleTree.Growth
open Relation Set
open scoped Classical
noncomputable section
set_option maxHeartbeats 180000

open Book.Clear.Order.Layout
open SaddleKin (Side)
open Balance.Zigzag
open Crossing
namespace Page
variable {d : Side} {n : ℕ} {i j : Tile d n} {x y : ℕ}

def rank : Tile d n → ℕ
  | .cap i _ _ => i - upper d n
  | .wing k => k.val+1
  | .bar _ => n+3
  | .lip _ => n+4

def peak : Tile d n → ℕ
  | .cap i _ _ => i+1
  | .wing k => rep d n (tip k)
  | .bar i => 2*i.val+1
  | .lip _ => 2*n

def parent (h : 0 < n) : Tile d n → Tile d n
  | .cap k lo hi => if e : upper d n < k then .cap (k-1) (by omega) (by omega) else spine d n
  | .wing k => level d (Strip.before k)
  | .bar i => level d (Strip.station i)
  | .lip _ => .bar ⟨n-1,by omega⟩

theorem rank_level (d : Side) (i : Fin n) : rank (level d i) = i.val := by
  unfold level
  split
  · simp_all [rank,spine]
  simp only [rank]
  omega

theorem rank_decreases (h : 0 < n) (i : Tile d n) (a : i ≠ spine d n) :
    rank (parent h i) < rank i := by
  cases i with
  | cap k lo hi =>
    have g : upper d n < k := lt_of_le_of_ne lo (fun t => a (by subst k; rfl))
    simp only [parent,dite_eq_left g,rank]
    omega
  | wing j =>
    rw [parent,rank_level]
    exact Nat.lt_succ_self _
  | bar i =>
    rw [parent,rank_level,rank]
    exact (Strip.station i).isLt.trans (by omega)
  | lip _ =>
    rw [parent,rank,rank]
    omega

def ordered (d : Side) (h : 0 < n) : Rooted (Tile d n) where
  root := spine d n
  parent := parent h
  rank := rank
  small := Nat.sub_self _
  drops := rank_decreases h

theorem named {i : Fin n} {k : ℕ} (e : Strip.carries i k) (d : Side) :
    rep d n k ∈ vertices (level d i) := by
  rcases e with ⟨a,rfl|rfl⟩|⟨j,rfl,rfl|rfl|rfl⟩
  · rw [first d (Nat.zero_lt_of_lt i.isLt),level,dite_eq_left a]
    exact .inl rfl
  · rw [last,level,dite_eq_left a]
    exact .inr (.inl rfl)
  all_goals
    rw [level,dite_eq_right (show (Strip.after j).val ≠ 0 from Nat.succ_ne_zero _)]
  · exact .inl rfl
  · exact .inr (.inl rfl)
  exact .inr (.inr rfl)

theorem cap_step (h : 0 < n) {k : ℕ} (lo : upper d n ≤ k) (hi : k ≤ 2*n+2)
    (a : (Tile.cap k lo hi) ≠ spine d n) :
    0 ∈ vertices (parent h (.cap k lo hi)) ∧ k ∈ vertices (parent h (.cap k lo hi)) := by
  have g : upper d n < k := lt_of_le_of_ne lo (fun t => a (by subst k; rfl))
  simp only [parent,dite_eq_left g,vertices,indices,Set.mem_insert_iff,Set.mem_singleton_iff]
  exact ⟨.inl trivial,.inr (.inr (by omega))⟩

theorem lip_step (h : 0 < n) :
    2*n-1 ∈ vertices (parent h (Tile.lip (d:=.left) rfl)) ∧
    2*n+1 ∈ vertices (parent h (Tile.lip (d:=.left) rfl)) := by
  constructor
  · exact Or.inr (Or.inl (show 2*n-1 = 2*(n-1)+1 by omega))
  · exact Or.inr (Or.inr (show 2*n+1 = rep .left n (n-1+1) by
      rw [show n-1+1 = n by omega,last]; rfl))

#print axioms rank_decreases
#print axioms named
end Page
end
end TriangleTree.Growth
