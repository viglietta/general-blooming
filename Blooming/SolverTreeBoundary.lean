import SolverTreePatch
import SolverSampleLayoutCode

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

def next (n x : ℕ) : ℕ := if x = 2*n+3 then 0 else x+1

def includes (i : Tile d n) (x : ℕ) := x ∈ vertices i ∧ next n x ∈ vertices i

theorem outside_iff (h : 0 < n) (a : includes i x) :
    outer i x (next n x) ↔ x = 2*n+3 := by
  have g := valid h i
  unfold Span.Valid at g
  simp only [includes,vertices,mem_insert_iff,mem_singleton_iff] at a
  unfold outer
  by_cases t : x = 2*n+3
  · rw [next,ite_eq_left t] at a ⊢
    omega
  rw [next,ite_eq_right t] at a ⊢
  omega

theorem unique (h : 0 < n) (a : includes i x) (b : includes j x) : i = j := by
  by_contra e
  have z : x ≠ next n x := by unfold next; split <;> omega
  have v := opposite h ⟨a.1,b.1⟩ ⟨a.2,b.2⟩ z e
  rw [outside_iff h a,outside_iff h b] at v
  tauto

theorem base (d : Side) (n : ℕ) : includes (spine d n) (upper d n) := by
  have h := limits d n
  rw [includes,next,ite_eq_right (by omega)]
  exact ⟨.inr (.inl rfl),.inr (.inr rfl)⟩

theorem mount (i : Fin n) : includes (Tile.bar (d:=d) i) (2*i.val) := by
  rw [includes,next,ite_eq_right (by omega)]
  exact ⟨.inl rfl,.inr (.inl rfl)⟩

theorem tail (d : Side) (n : ℕ) : includes (extra d n true) (2*n+3) := by
  rw [includes,next,ite_eq_left rfl]
  exact ⟨.inr (.inr rfl),.inl rfl⟩

theorem gap (d : Side) (i : Fin n) (w : i.val+1 < n ∨ d = .right) :
    includes (Tile.bar (d:=d) i) (2*i.val+1) := by
  rw [includes,next,ite_eq_right (by omega)]
  refine ⟨.inr (.inl rfl),.inr (.inr ?_)⟩
  change 2*i.val+1+1 = rep d n (i.val+1)
  unfold rep
  split
  · omega
  have : d = .right := w.resolve_left (by assumption)
  subst d; simp only [upper]; omega

#print axioms unique
#print axioms gap
end Page
end
end TriangleTree.Growth
