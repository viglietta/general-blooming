import SolverTreeNodes

namespace TriangleTree.Growth
open Relation Set
open scoped Classical
noncomputable section
set_option maxHeartbeats 180000

open Book.Jacket Book.Jacket.Casing
open Blade.Joint (Corner)
open Book.Clear.Order.Layout
open SaddleKin (Side)
open Fill (hubs index index_value rays)
namespace Node
variable {d : Side} {n : ℕ} {α : Type}

theorem tiles (d : Side) (j : Fin (2*n+3+1)) :
    ∃ i : Tile d n, j.val ∈ Page.vertices i := by
  by_cases k : j.val < 2*n
  · let t : Fin n := ⟨j.val/2,by omega⟩
    refine ⟨.bar t,?_⟩
    simp only [Page.vertices,indices,mem_insert_iff,mem_singleton_iff,t]
    omega
  by_cases q : j.val = 2*n+3
  · exact ⟨extra d n true,.inr (.inr q)⟩
  by_cases z : upper d n ≤ j.val
  · exact ⟨.cap j.val z (by omega),.inr (.inl rfl)⟩
  cases d with
  | right => simp only [upper] at z; omega
  | left =>
    simp only [upper] at z
    exact ⟨.lip rfl,.inr (.inl (show j.val = 2*n by omega))⟩

theorem cover (d : Side) (h : 0 < n) (j : Fin (2*n+3+1)) :
    ∃ i : Tile d n, j ∈ range (array h i) := by
  obtain ⟨i,b⟩ := tiles d j
  have e : index (2*n+3) j.val = j := Fin.ext (index_value (by omega))
  exact ⟨i,e ▸ (page h b).2⟩

def ray (i : Fin (n+1)) := node (rays (n:=n+2) (by omega)) i
theorem ray_zero (i : Fin (n+1)) : ray i .apex = 0 :=
  Fin.ext (index_value (Nat.zero_le _))
theorem ray_one (i : Fin (n+1)) : (ray i .lo).val = i.val+1 :=
  index_value (show i.val+1 ≤ n+2 by omega)
theorem ray_two (i : Fin (n+1)) : (ray i .hi).val = i.val+2 :=
  index_value (show i.val+2 ≤ n+2 by omega)

theorem ray_shared {i j : Fin (n+1)} (s : (Rooted.line n).step i j) :
    edge (range (ray i)) (range (ray j)) := by
  have a : i.val ≠ 0 := fun e => s.1 (Fin.ext e)
  have b : i.val-1 = j.val := congrArg Fin.val s.2
  refine ⟨0,ray i .lo,?_,⟨⟨.apex,ray_zero i⟩,.apex,ray_zero j⟩,
    ⟨.lo,rfl⟩,.hi,?_⟩
  · intro e
    have := congrArg Fin.val e
    rw [Fin.val_zero,ray_one] at this
    omega
  apply Fin.ext
  rw [ray_one,ray_two]
  omega

#print axioms cover
#print axioms ray_shared
end Node
end
end TriangleTree.Growth
