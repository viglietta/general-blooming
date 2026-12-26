import SolverTreePage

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

theorem high (i : Tile d n) (a : i ≠ spine d n) (j : Tile d n) (ne : j ≠ i)
    (r : rank j ≤ rank i) (p : peak i ∈ vertices j) (k : ℕ)
    (lo : upper d n ≤ k) (hi : k ≤ 2*n+2) (eq : i = .cap k lo hi) : False := by
  subst i
  have g : upper d n < k := lt_of_le_of_ne lo (fun t => a (by subst k; rfl))
  have b := limits d n
  cases j with
  | cap l x y =>
    have : k ≠ l := fun t => ne (by subst k; rfl)
    simp only [peak,vertices,indices,rank,mem_insert_iff,mem_singleton_iff] at r p
    omega
  | wing t =>
    have w := bound d n (start t)
    have e := bound d n (tip t)
    have f := bound d n (stop t)
    simp only [peak,vertices,indices,mem_insert_iff,mem_singleton_iff] at p
    omega
  | bar _ | lip _ => simp only [rank] at r; omega

theorem older_wing {u v : Cut n} (s : v < u) :
    peak (.wing u : Tile d n) ∉ vertices (.wing v : Tile d n) := by
  have g := wings d s
  obtain ⟨p,q,_⟩ := valid (Nat.zero_lt_of_lt (show u.val < n by omega)) (Tile.wing (d:=d) u)
  intro m
  simp only [Outside,peak,vertices,indices,mem_insert_iff,mem_singleton_iff] at g p q m
  omega

theorem fresh_wing (k : Cut n) (j : Tile d n)
    (ne : j ≠ .wing k) (r : rank j ≤ rank (Tile.wing (d:=d) k)) :
    peak (Tile.wing (d:=d) k) ∉ vertices j := by
  cases j with
  | cap l lo hi =>
    obtain ⟨p,q,r'⟩ := order k
    have t := q.trans_le r'
    have b := limits d n
    simp only [peak,vertices,indices,rep,ite_eq_left t,mem_insert_iff,mem_singleton_iff]
    omega
  | wing v =>
    have z : v.val ≠ k.val := fun t => ne (by rw [Fin.ext t])
    simp only [rank] at r
    exact older_wing (d:=d) (u:=k) (v:=v) (show v.val < k.val by omega)
  | bar _ | lip _ => simp only [rank] at r; omega

#print axioms fresh_wing
end Page
end
end TriangleTree.Growth
