import SolverFanGapJoin

noncomputable section
namespace TriangleTree.Book.Jacket
open SaddleShell Set
open scoped Classical
set_option maxHeartbeats 340000
set_option maxRecDepth 4096

namespace Quilt
open FanSample.Deck (LinearTest)
open Casing (depth endpoint node pairIDs)
open Fill (Mesh index)
open TriangleTree.Blade.Joint (Corner)
variable {n : ℕ} {μ : ℝ} {ι : Type}
    {M : Profile n μ} {x : Point} {S T : Set (Pin n)}
    {b : Bool} {i j : Fin (n+1)}

def matchEnd (d b : Bool) := if d then !b else b

theorem match_hit {u : ℝ} (d : Bool) (h : hits u b) :
    hits (parameter d u) (matchEnd d b) := by
  cases d
  · exact h
  exact hits_reverse h

variable {α κ : Type} {m : ℕ} {N : Profile m μ}
    {f : Fin (n+1) → α} {D : Mesh ι n} {g : Fin (n+1) → Prop}
    {r : Fin (m+1) → α} {E : Mesh κ m} {h : Fin (m+1) → Prop}
    {R U : Set (Bool × α)} {y : Point} {qj : Fin (m+1)}

namespace Local

theorem on_seam (a : Local M f D g y R) (b : Local N r E h y U)
    (d : Bool) (a₁ : ¬ g i) (b₁ : ¬ h qj) (c : y ∈ Block.wall M i)
    (agree : ∀ w, f (endpoint i w) = r (endpoint qj (matchEnd d w)))
    (join : ∀ u z, u ∈ UnitRange → z ∈ UnitRange →
      Block.mark M i u z = Block.mark N qj (parameter d u) z) : Share R U := by
  obtain ⟨u,hu,z,hz,e⟩ := c
  obtain ⟨x,S,l,m,p,rfl⟩ := a
  obtain ⟨v,T,k,t,q,rfl⟩ := b
  have eq : x = M.A.edge i u z := block_inj M (l.trans e)
  have eg : v = N.A.edge qj (parameter d u) z :=
    block_inj N ((k.trans e).trans (join _ _ hu hz))
  subst x v
  obtain ⟨w,g⟩ := has_hit u
  obtain ⟨s,a⟩ := has_hit z
  have x := meets_edge p a₁ m hu hz g a
  have y := meets_edge q b₁ t (interval d hu) hz (match_hit d g) a
  exact ⟨_,mem_image_of_mem _ x,⟨_,y,Prod.ext rfl (agree w).symm⟩⟩
end Local

theorem not_adjacent {j' : Fin (n+1)} (p : M.A.left i ≠ j')
    (q : M.A.right i ≠ j') (r : i ≠ j') :
    Disjoint (Block.wall M i) (Block.wall M j') := by
  rw [Set.disjoint_left]
  rintro _ ⟨u,a,z,b,rfl⟩ k
  rw [Block.wall_eq] at k
  obtain ⟨x,⟨_,l⟩,e⟩ := k
  have t : x = M.A.edge i u z := block_inj M e
  subst x
  rcases M.A.edge_meets M.F r a b l with ⟨h,_⟩|⟨h,_⟩
  · exact p h.symm
  exact q h.symm

#print axioms Local.on_seam
end Quilt
end TriangleTree.Book.Jacket
