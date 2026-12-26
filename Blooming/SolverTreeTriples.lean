import SolverTreeCount

namespace TriangleTree.Growth
open Relation Set
open scoped Classical
noncomputable section
set_option maxHeartbeats 180000

variable {ι α : Type}

def triangle (s : Set α) :=
  ∃ x y z, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ s = {x,y,z}

def edge (s t : Set α) :=
  ∃ x y, x ≠ y ∧ x ∈ s ∩ t ∧ y ∈ s ∩ t

namespace triangle
variable {s t : Set α}

theorem size [Fintype α] (p : triangle s) : Fintype.card {x // x ∈ s} = 3 := by
  revert p
  suffices ∀ [Fintype {x // x ∈ s}], triangle s → Fintype.card {x // x ∈ s} = 3 from this
  intro inst p
  obtain ⟨x,y,z,a,b,c,rfl⟩ := p
  let f : Fin 3 → {w // w ∈ ({x,y,z} : Set α)}
    | 0 => ⟨x,.inl rfl⟩
    | 1 => ⟨y,.inr (.inl rfl)⟩
    | 2 => ⟨z,.inr (.inr rfl)⟩
  have inj : Function.Injective f := by
    intro i j h
    have e := congrArg Subtype.val h
    have g (q : Fin 3) : q = 0 ∨ q = 1 ∨ q = 2 := by omega
    rcases g i with rfl|rfl|rfl <;> rcases g j with rfl|rfl|rfl <;>
      first | rfl | exact (a e).elim | exact (b e).elim | exact (c e).elim
            | exact (a e.symm).elim | exact (b e.symm).elim | exact (c e.symm).elim
  have sur : Function.Surjective f := by
    rintro ⟨w,h⟩
    rcases h with rfl|rfl|rfl
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩
    exact ⟨2,rfl⟩
  exact (@Fintype.card_congr _ _ _ inst (Equiv.ofBijective f ⟨inj,sur⟩)).symm.trans (Fintype.card_fin _)

theorem spare (p : triangle s) (e : edge s t) :
    ∃ z, ∀ x ∈ s, x ≠ z → x ∈ t := by
  obtain ⟨a,b,c,_,_,_,rfl⟩ := p
  obtain ⟨u,v,ne,⟨g,h⟩,⟨k,l⟩⟩ := e
  simp only [mem_insert_iff,mem_singleton_iff] at g k ⊢
  rcases g with g|g|g <;> rcases k with k|k|k <;> subst u <;> subst v
  all_goals first
    | exact (ne rfl).elim
    | solve | refine ⟨a,?_⟩; rintro x (rfl|rfl|rfl) n <;> first | assumption | exact (n rfl).elim
    | solve | refine ⟨b,?_⟩; rintro x (rfl|rfl|rfl) n <;> first | assumption | exact (n rfl).elim
    | solve | refine ⟨c,?_⟩; rintro x (rfl|rfl|rfl) n <;> first | assumption | exact (n rfl).elim

end triangle
#print axioms triangle.size
#print axioms triangle.spare
end
end TriangleTree.Growth
