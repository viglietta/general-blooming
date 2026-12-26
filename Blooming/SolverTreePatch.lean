import SolverTreeEdges
import SolverTreeHigh
import SolverTreeEndpoints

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

theorem fresh_bar (k : Fin n) (j : Tile d n) (ne : j ≠ .bar k)
    (r : rank j ≤ rank (Tile.bar (d:=d) k)) :
    peak (Tile.bar (d:=d) k) ∉ vertices j := by
  have b := limits d n
  have z (i : ℕ) : 2*k.val+1 ≠ rep d n i := by unfold rep; split <;> omega
  cases j with
  | cap l lo hi =>
    simp only [peak,vertices,indices,mem_insert_iff,mem_singleton_iff]; omega
  | wing v => simp only [peak,vertices,indices,mem_insert_iff,mem_singleton_iff,z,or_self,not_false_eq_true]
  | bar v =>
    have t : v.val ≠ k.val := fun e => ne (by rw [Fin.ext e])
    change 2*k.val+1 ∉ _
    intro hz
    rcases hz with w|w|w
    · change _ = 2*v.val at w; omega
    · change _ = 2*v.val+1 at w; omega
    exact z _ w
  | lip _ => simp only [rank] at r; omega

theorem fresh_lip (h : 0 < n) (j : Tile .left n) (ne : j ≠ .lip rfl) :
    2*n ∉ vertices j := by
  have z (i : ℕ) : 2*n ≠ rep .left n i := by unfold rep; simp only [upper]; split <;> omega
  cases j with
  | cap l lo hi =>
    simp only [upper] at lo
    simp only [vertices,indices,mem_insert_iff,mem_singleton_iff]; omega
  | wing v => simp only [vertices,indices,mem_insert_iff,mem_singleton_iff,z,or_self,not_false_eq_true]
  | bar v =>
    intro hz
    rcases hz with w|w|w
    · change _ = 2*v.val at w; omega
    · change _ = 2*v.val+1 at w; omega
    exact z _ w
  | lip _ => exact (ne rfl).elim

theorem new_corner (h : 0 < n) (i : Tile d n) (a : i ≠ spine d n)
    (j : Tile d n) (ne : j ≠ i) (r : rank j ≤ rank i) : peak i ∉ vertices j := by
  cases i with
  | cap k l u => exact fun m => high _ a j ne r m k l u rfl
  | wing k => exact fresh_wing k j ne r
  | bar k => exact fresh_bar k j ne r
  | lip e => subst d; exact fresh_lip h j ne

def patch (d : Side) (h : 0 < n) : Patch (Tile d n) ℕ where
  toRooted := ordered d h
  corners := vertices
  tip := peak
  old := old h
  fresh := new_corner h
  hinge := by
    intro i a
    obtain ⟨x,y,g,u,v,_⟩ := endpoints h i a
    exact ⟨x,y,g,u,v⟩

theorem unbranched (d : Side) (h : 0 < n) : (patch d h).Unbranched := at_most_two h

#print axioms new_corner
#print axioms unbranched
end Page
end
end TriangleTree.Growth
