import SolverSection

namespace FiniteDrawing.Signs
open LeanCanny.ETR Set

def incident {X : Type} [TopologicalSpace X] (A B : Set X) :=
  (∃ x ∈ B, x ∈ closure A) ∨ (∃ x ∈ A, x ∈ closure B)

theorem live_contact {X : Type} [TopologicalSpace X] {A B : Set X}
    (h : incident A B) : A.Nonempty ∧ B.Nonempty := by
  have key {U : Set X} {x} (e : x ∈ closure U) : U.Nonempty := by
    by_contra g
    rw [not_nonempty_iff_eq_empty.mp g,closure_empty] at e
    exact e
  rcases h with ⟨x,b,e⟩|⟨x,a,e⟩
  · exact ⟨key e,x,b⟩
  · exact ⟨⟨x,a⟩,key e⟩

variable {n : ℕ} {f : Formula} {I : Type} {E : I → I → Prop}
    {U : I → Set (Fin n → ℝ)}

structure Pieces (n : ℕ) (f : Formula) (U : I → Set (Fin n → ℝ)) (E : I → I → Prop) : Prop where
  total : ∀ x ∈ accepted n f, ∃ i, x ∈ U i
  sample : ∀ i, (U i).Nonempty → ∃ x ∈ accepted n f, U i = shadow n f x
  contact : ∀ i j, E i j ↔ incident (U i) (U j)

namespace Pieces
variable (P : Pieces n f U E)
include P
theorem ambient (h : f.arity ≤ n) (i : I) : U i ⊆ accepted n f := by
  intro x a
  obtain ⟨y,b,e⟩ := P.sample i ⟨x,a⟩
  rw [e] at a
  exact shadow_allowed h b a

theorem connect (h : f.arity ≤ n) (small : LocalFinite n f)
    {i : I} {x y} (a : x ∈ U i) (b : y ∈ accepted n f) (c : y ∈ closure (U i)) :
    JoinedIn (accepted n f) x y := by
  obtain ⟨z,d,e⟩ := P.sample i ⟨x,a⟩
  have hx := P.ambient h i a
  rw [e] at a c
  exact (approach h small d hx (subset_closure a)).symm.trans (approach h small d b c)

theorem cover (h : f.arity ≤ n) (small : LocalFinite n f) :
    Bridge.Succinct.Cover (accepted n f) U E := by
  have inside (i : I) (x) (a : x ∈ U i) (y) (b : y ∈ U i) :=
    P.connect h small a (P.ambient h i b) (subset_closure b)
  refine ⟨?_,inside,?_,fun i j e => live_contact ((P.contact i j).mp e),?_⟩
  · exact Subset.antisymm (iUnion_subset (P.ambient h)) (fun x hx => mem_iUnion.mpr (P.total x hx))
  · intro i j e x a y b
    rcases (P.contact i j).mp e with ⟨z,k,m⟩|⟨z,k,m⟩
    · exact (P.connect h small a (P.ambient h j k) m).trans (inside j z k y b)
    · exact (inside i x a z k).trans (P.connect h small b (P.ambient h i k) m).symm
  · intro i j z a b
    exact ⟨(P.contact i j).mpr (.inl ⟨z,a,b⟩),(P.contact j i).mpr (.inr ⟨z,a,b⟩)⟩

theorem path_iff [Finite I] (h : f.arity ≤ n) (small : LocalFinite n f) (x y : Fin n → ℝ) :
    JoinedIn (accepted n f) x y ↔ ∃ i j, x ∈ U i ∧ y ∈ U j ∧ SingleCut.Reach E i j :=
  (P.cover h small).joined_iff x y
end Pieces

#print axioms Pieces.cover
#print axioms Pieces.path_iff
end FiniteDrawing.Signs
