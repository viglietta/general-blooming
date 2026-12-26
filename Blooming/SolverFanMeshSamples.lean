import SolverFanMeshGeneral

noncomputable section
namespace TriangleTree.Deform
open SaddleShell (Point)
open TriangleTree.Blade.Joint (Corners Corner PrivateInteriors starts)
open FanSample.Deck (vertices)
open scoped Classical
set_option maxHeartbeats 265000
variable {α ι β : Type} [Fintype α] {p : α → Point} {d : ℝ} {K : Set (Set α)}
    {D : FiniteDrawing.Data β} {j : ι → β} {L : β → Set α} {N : ι → Corner → α}
    {a b : ι → Face}

theorem Gap.samples (g : Gap K p d) (pos : 0 < d) (h : General p) (M : Marks α)
    (included : ∀ i, L i ∈ K) (samples : ∀ i, starts D i = p '' (L i))
    (labels : Function.Injective j)
    (each : ∀ i, L (j i) = {N i .apex,N i .lo,N i .hi})
    (proper : ∀ i, Function.Injective (N i))
    (unique : ∀ i q, L (j i) ⊆ L q → q = j i)
    (given : ∀ i (c : Corner), c.get (a i) = p (N i c))
    (present : ∀ i (c : Corner), (c.get (a i),c.get (b i)) ∈ D (j i)) :
    Corners D j a b ∧ PrivateInteriors D j a := by
  have read (i : ι) : a i = ⟨p (N i .apex),p (N i .lo),p (N i .hi)⟩ := by
    rw [← given,← given,← given]
    rfl
  have good (i : ι) : 0 < Book.Spine.size (a i) := by
    rw [read]
    exact h.proper (i:=N i .hi) (j:=N i .lo) (k:=N i .apex) M ((proper i).ne (by intro e; cases e))
      ((proper i).ne (by intro e; cases e)) ((proper i).ne (by intro e; cases e))
  refine ⟨⟨labels,fun i => present i .apex,fun i => present i .lo,
    fun i => present i .hi,good⟩,g.private_labels pos included samples ?_ good ?_⟩
  · intro i
    rw [samples,each,read]
    simp [vertices]
  intro i q sub
  rw [samples,samples] at sub
  apply unique
  intro x m
  obtain ⟨y,k,e⟩ := sub (show p x ∈ p '' L (j i) from ⟨x,m,rfl⟩)
  exact (h.one_to_one M e) ▸ k

#print axioms Gap.samples
end TriangleTree.Deform
