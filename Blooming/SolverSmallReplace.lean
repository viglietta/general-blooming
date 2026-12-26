import SolverSmallSupport
import SolverSmallSubfaces
import SolverDeformGap

noncomputable section
namespace TriangleTree.SmallTest
open Finset Bridge.Workspace Bridge.Workspace.Triangular.BoxCut
open FiniteDrawing.FiniteZero.Thom
open scoped Classical
set_option maxHeartbeats 200000

open SaddleShell (Point)
open Deform (place Gap Allowed Apart hull_of_mass of_hull)
variable {J α ι : Type} [Fintype α] {p : α → Point} {f : ι → J → α} {u v : α → ℝ}

theorem mass_in {i : ι} {a : J → J} {x : Point}
    (h : x ∈ region ((p ∘ f i) ∘ a)) :
    ∃ u, Allowed (complex f) u ∧ Deform.total u = 1 ∧ place p u = x ∧
      ∀ k ∉ Set.range (f i ∘ a), u k = 0 := by
  let s := Set.range (f i ∘ a)
  have w : x ∈ convexHull ℝ (p '' s) := by
    rw [show s = Set.range (f i ∘ a) from rfl, imageRange]
    exact h
  obtain ⟨u,m,b,e,z⟩ := of_hull (show s ∈ ({s} : Set (Set α)) from rfl) w
  refine ⟨u,⟨m.pos,_,⟨i,rfl⟩,?_⟩,b,e,z⟩
  intro k l
  exact z k (fun ⟨j,y⟩ => l ⟨a j,y⟩)

theorem restricted {i j : ι} {a b : J → J} {d : ℝ}
    (g : Gap (complex f) p d)
    (l : ∀ k, k ∈ Set.range (f i ∘ a) → k ∉ Set.range (f j ∘ b)) :
    ClearAt ((p ∘ f i) ∘ a) ((p ∘ f j) ∘ b) d := by
  intro x h y k
  obtain ⟨u,m,t,rfl,z⟩ := mass_in (f:=f) (i:=i) (a:=a) h
  obtain ⟨v,n,s,rfl,w⟩ := mass_in (f:=f) (i:=j) (a:=b) k
  refine g u v m n ?_ t s
  intro k
  by_cases e : k ∈ Set.range (f i ∘ a)
  · exact .inr (w _ (l _ e))
  exact .inl (z k e)

theorem replace_gap {d : ℝ} (a : Reindexed (fun i => p ∘ f i) d)
    (b : ∃ e > 0, Gap (complex f) p e) : Gap (complex f) p d := by
  obtain ⟨e,r,g⟩ := b
  intro u v h k l m n
  obtain ⟨i,c,w,x⟩ := occupied p h m
  obtain ⟨j,t,y,z⟩ := occupied p k n
  refine a i j c t ⟨e,r,restricted (f:=f) (i:=i) (j:=j) (a:=c) (b:=t) g ?_⟩ _ x _ z
  exact fun q d f => (l q).elim (w q d) (y q f)

#print axioms replace_gap

end TriangleTree.SmallTest
