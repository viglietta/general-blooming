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

theorem endpoints (h : 0 < n) (i : Tile d n) (a : i ≠ spine d n) :
    ∃ x y, x ≠ y ∧ x ∈ vertices i ∩ vertices (parent h i) ∧
      y ∈ vertices i ∩ vertices (parent h i) ∧
      ∀ z ∈ vertices i, z = x ∨ z = y ∨ z = peak i := by
  have v := valid h i
  cases i with
  | cap k lo hi =>
    obtain ⟨p,q⟩ := cap_step h lo hi a
    refine ⟨0,k,v.1.ne,⟨.inl rfl,p⟩,⟨.inr (.inl rfl),q⟩,?_⟩
    exact fun _ m => m
  | wing k =>
    obtain ⟨p,q⟩ := Strip.diagonal k
    refine ⟨rep d n (start k),rep d n (stop k),(v.1.trans v.2.1).ne,
      ⟨.inl rfl,named p.1 d⟩,⟨.inr (.inr rfl),named q.1 d⟩,?_⟩
    exact fun _ m => Or.imp_right Or.symm m
  | bar k =>
    obtain ⟨p,q⟩ := Strip.attachment k
    have b := named p d
    rw [show rep d n k.val = 2*k.val from ite_eq_left k.isLt] at b
    refine ⟨2*k.val,rep d n (k.val+1),(v.1.trans v.2.1).ne,
      ⟨.inl rfl,b⟩,⟨.inr (.inr rfl),named q d⟩,?_⟩
    exact fun _ m => Or.imp_right Or.symm m
  | lip e =>
    subst d
    obtain ⟨p,q⟩ := lip_step h
    refine ⟨2*n-1,2*n+1,(v.1.trans v.2.1).ne,
      ⟨.inl rfl,p⟩,⟨.inr (.inr rfl),q⟩,?_⟩
    exact fun _ m => Or.imp_right Or.symm m

theorem old (h : 0 < n) (i : Tile d n) (a : i ≠ spine d n) :
    ∀ x ∈ vertices i, x ≠ peak i → x ∈ vertices (parent h i) := by
  obtain ⟨x,y,_,u,v,p⟩ := endpoints h i a
  intro z hz ne
  rcases p z hz with rfl|rfl|e
  · exact u.2
  · exact v.2
  exact (ne e).elim

#print axioms old
end Page
end
end TriangleTree.Growth
