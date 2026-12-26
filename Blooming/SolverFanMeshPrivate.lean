import SolverFanMeshMass
import SolverFanInteriorMeet

noncomputable section
namespace TriangleTree.Deform
open SaddleShell (Point)
open scoped Classical
set_option maxHeartbeats 290000
variable {α : Type} [Fintype α] {K : Set (Set α)} {d : ℝ}
    {p : α → Point} {u v : α → ℝ} {s t : Set α} {x : Point}

theorem Gap.common (g : Gap K p d) (pos : 0 < d) (a : s ∈ K) (b : t ∈ K) :
    convexHull ℝ (p '' s) ∩ convexHull ℝ (p '' t) ⊆
      convexHull ℝ ((p '' s) ∩ (p '' t)) := by
  rintro x ⟨l,r⟩
  obtain ⟨u,m,o,e,z⟩ := of_hull a l
  obtain ⟨v,n,w,f,y⟩ := of_hull b r
  have h := g.mass_unique pos m n (o.trans w.symm) (e.trans f.symm)
  subst v
  let A := Finset.univ.filter (fun i => u i ≠ 0)
  have k {i} (h : i ∈ Finset.univ) (j : i ∉ A) : u i = 0 :=
    Classical.byContradiction fun e => j (Finset.mem_filter.mpr ⟨h,e⟩)
  have one : ∑ i ∈ A, u i = 1 :=
    (Finset.sum_subset (Finset.filter_subset _ _) fun i h j => k h j).trans o
  have total : ∑ i ∈ A, u i • p i = x :=
    (Finset.sum_subset (Finset.filter_subset _ _) fun i h j => by rw [k h j,zero_smul]).trans e
  rw [← total]
  refine (convex_convexHull ℝ _).sum_mem (fun i _ => m.pos i) one ?_
  intro i h
  have q := (Finset.mem_filter.mp h).2
  exact subset_convexHull ℝ _ ⟨⟨i,Classical.byContradiction fun j => q (z i j),rfl⟩,
    ⟨i,Classical.byContradiction fun j => q (y i j),rfl⟩⟩

open TriangleTree.Blade.Joint (PrivateInteriors starts private_of_meet)
open FanSample.Deck (vertices)

theorem Gap.private_labels {ι β : Type} {D : FiniteDrawing.Data β} {j : ι → β}
    {a : ι → Face} {L : β → Set α}
    (g : Gap K p d) (pos : 0 < d) (included : ∀ i, L i ∈ K)
    (samples : ∀ i, starts D i = p '' (L i))
    (triangle : ∀ i, vertices (a i) = starts D (j i))
    (proper : ∀ i, 0 < Book.Spine.size (a i))
    (unique : ∀ i q, starts D (j i) ⊆ starts D q → q = j i) :
    PrivateInteriors D j a := by
  refine private_of_meet proper ?_ ?_
  · intro i q
    change _ ∩ convexHull ℝ (starts D q) ⊆ _
    rw [triangle,samples,samples]
    exact g.common pos (included _) (included _)
  intro i q
  rw [triangle]
  exact unique i q

#print axioms Gap.common
#print axioms Gap.private_labels
end TriangleTree.Deform
