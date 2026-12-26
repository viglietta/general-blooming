import SolverFanBridgeHinges

noncomputable section
namespace TriangleTree.SmallTest.Drawing
open SaddleShell (Point)
open FiniteDrawing Relation Set
open Blade.Joint (starts)
open scoped Classical
set_option maxHeartbeats 240000

variable {D : Type} {F : FiniteDrawing.Data D} {i j : D} {p q : Point × Point}

private theorem three_points {α : Type} {s : Set α} (h : Growth.triangle s)
    {x y z : α} (u : x ≠ y) (v : z ≠ x) (w : z ≠ y)
    (a : x ∈ s) (b : y ∈ s) (c : z ∈ s) : s = {x,y,z} := by
  obtain ⟨r,t,f,_,_,_,rfl⟩ := h
  ext g
  simp only [mem_insert_iff,mem_singleton_iff] at a b c ⊢
  grind

private theorem two_points {α : Type} {s t : Set α}
    (h : Growth.triangle s) (k : Growth.triangle t) (n : s ≠ t)
    {x y : α} (u : x ≠ y) (a : x ∈ s ∩ t) (b : y ∈ s ∩ t) : s ∩ t = {x,y} := by
  apply Subset.antisymm
  · intro z c
    by_contra l
    have v : z ≠ x := fun e => l (.inl e)
    have w : z ≠ y := fun e => l (.inr e)
    exact n ((three_points h u v w a.1 b.1 c.1).trans
      (three_points k u v w a.2 b.2 c.2).symm)
  rintro z (e|e)
  · exact (show z = x from e).symm ▸ a
  exact (show z = y from e).symm ▸ b

private theorem reached {x y : Point} {s t : Set Point}
    (h : convexHull ℝ s ∩ convexHull ℝ t ⊆ convexHull ℝ (s ∩ t))
    (e : s ∩ t = {x,y}) :
    convexHull ℝ s ∩ convexHull ℝ t = segment ℝ x y := by
  have r : convexHull ℝ (s ∩ t) ⊆ convexHull ℝ s ∩ convexHull ℝ t :=
    subset_inter (convexHull_mono inter_subset_left) (convexHull_mono inter_subset_right)
  rw [Subset.antisymm h r,e,convexHull_pair]

variable (w : Genuine F)
include w

theorem Genuine.segment_pair (d : i ≠ j) (e : p ≠ q)
    (a : p ∈ F i) (b : p ∈ F j) (c : q ∈ F i) (k : q ∈ F j) :
    p.1 ≠ q.1 ∧ p.2 ≠ q.2 ∧
    polygon F i ∩ polygon F j = segment ℝ p.1 q.1 ∧
    outline F i ∩ outline F j = segment ℝ p.2 q.2 := by
  obtain ⟨P,r⟩ := w.rigid
  have y : p.2 ≠ q.2 := fun h => e (w.pins i j p a q k h).1
  have x : p.1 ≠ q.1 := fun h =>
    y ((r i p a).symm.trans ((congrArg (P i).f h).trans (r i q c)))
  have l : starts F i ∩ starts F j = {p.1,q.1} :=
    two_points (w.three i) (w.three j) (w.distinct.ne d) x
      ⟨⟨p,a,rfl⟩,⟨p,b,rfl⟩⟩ ⟨⟨q,c,rfl⟩,⟨q,k,rfl⟩⟩
  refine ⟨x,y,reached (s:=starts F i) (t:=starts F j) (w.original i j) l,
    reached (s:=stops F i) (t:=stops F j) (w.developed i j) ?_⟩
  apply Subset.antisymm
  · intro z m
    obtain ⟨v,rfl,u,g,_⟩ := w.common_vertex m.1 m.2
    have h : v.1 ∈ starts F i ∩ starts F j := ⟨⟨v,u,rfl⟩,⟨v,g,rfl⟩⟩
    rw [l,mem_insert_iff,mem_singleton_iff] at h
    rw [mem_insert_iff,mem_singleton_iff,← r i v u,← r i p a,← r i q c]
    exact h.imp (congrArg _) (congrArg _)
  rintro _ (rfl|h)
  · exact ⟨⟨p,a,rfl⟩,⟨p,b,rfl⟩⟩
  exact ⟨⟨q,c,Eq.symm h⟩,⟨q,k,Eq.symm h⟩⟩

#print axioms Genuine.segment_pair
end TriangleTree.SmallTest.Drawing
