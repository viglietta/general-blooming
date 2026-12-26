import SolverSmallHull

noncomputable section
namespace TriangleTree.SmallTest
open Finset Bridge.Workspace Bridge.Workspace.Triangular.BoxCut
open FiniteDrawing.FiniteZero.Thom
open scoped Classical
set_option maxHeartbeats 200000

open SaddleShell (Point)
open Deform (place Gap Allowed Apart hull_of_mass of_hull)
variable {J α ι : Type} [Fintype α] {p : α → Point} {f : ι → J → α} {u v : α → ℝ}

def complex (f : ι → J → α) := Set.range (fun i => Set.range (f i))

theorem support (h : Allowed (complex f) u) (b : Deform.total u = 1) :
    ∃ (i : ι) (a : J → J), ∀ k, k ∈ Set.range (f i ∘ a) ↔ u k ≠ 0 := by
  obtain ⟨_,⟨i,rfl⟩,w⟩ := h.localize
  have e (k : α) (g : u k ≠ 0) : k ∈ Set.range (f i) := by
    by_contra l; exact g (w k l)
  have nonempty : ∃ k, u k ≠ 0 := by
    by_contra! a
    simp [Deform.total,a] at b
  obtain ⟨k,hk⟩ := nonempty
  obtain ⟨j,rfl⟩ := e k hk
  let a := fun y => if u (f i y) = 0 then j else y
  refine ⟨i,a,fun k => ?_⟩
  constructor
  · rintro ⟨t,rfl⟩
    dsimp only [Function.comp_apply,a]
    split
    · exact hk
    assumption
  intro m
  obtain ⟨t,rfl⟩ := e k m
  exact ⟨t,by simp [a,m]⟩

omit [Fintype α] in theorem imageRange (g : J → α) (p : α → Point) :
    p '' Set.range g = Set.range (p ∘ g) := by
  ext x
  constructor
  · rintro ⟨_,⟨j,rfl⟩,rfl⟩
    exact ⟨j,rfl⟩
  rintro ⟨j,rfl⟩
  exact ⟨g j,⟨j,rfl⟩,rfl⟩

theorem occupied (p : α → Point) (h : Allowed (complex f) u) (b : Deform.total u = 1) :
    ∃ (i : ι) (a : J → J), (∀ k ∈ Set.range (f i ∘ a), u k ≠ 0) ∧
      place p u ∈ region ((p ∘ f i) ∘ a) := by
  obtain ⟨i,a,c⟩ := support h b
  refine ⟨i,a,fun k => (c k).mp,?_⟩
  have w := hull_of_mass (p:=p) (s:=Set.range (f i ∘ a)) h.pos
    (fun k m => not_not.mp (mt (c k).mpr m)) b
  rw [imageRange] at w
  exact w

#print axioms occupied

end TriangleTree.SmallTest
