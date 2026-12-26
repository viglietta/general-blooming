import SolverWingStations

namespace TriangleTree.Comparisons
open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open SaddleMount.AcyclicStress Finset
open scoped Classical
noncomputable section
variable {k : ℕ} {I : SingleCut.Instance k}

set_option maxHeartbeats 550000

def earlyL : A I → Prop
  | .x (.inl _) => True
  | _ => False

def lateR : B I → Prop
  | .b (.inr _) => True
  | _ => False

def broad (i : A I) (j : B I) : Prop :=
  let b := rect (padded I) (selector I) (marked I) i j
  ∃ c, b = some (FreeNet.Distributed.wall c,full) ∨ b = some (full,FreeNet.Distributed.wall c)

theorem broad_cases (i : A I) (j : B I) (a : ¬vacant I i j)
    (b : ¬broad i j) :
    (∃ e, i = .x (.inl e)) ∧ ((∃ d, j = .b (.inl d)) ∨ j = .g) := by
  change ¬rect (padded I) (selector I) (marked I) i j = none at a
  simp only [broad] at b
  rcases i with (e|⟨p,c⟩)|_|_|_|_|_ <;> rcases j with (d|⟨q,f⟩)|_|_|_
  · exact ⟨⟨e,rfl⟩,.inl ⟨d,rfl⟩⟩
  rotate_left 1
  · exact ⟨⟨e,rfl⟩,.inr rfl⟩
  all_goals
    simp only [rect] at a b
    try split_ifs at a b
  all_goals first
      | exact (a rfl).elim
      | exact (b ⟨false,.inl rfl⟩).elim
      | exact (b ⟨false,.inr rfl⟩).elim
      | exact (b ⟨true,.inl rfl⟩).elim
      | exact (b ⟨true,.inr rfl⟩).elim
      | exact (b ⟨c,.inr rfl⟩).elim
      | exact (b ⟨f,.inl rfl⟩).elim
      | contradiction

#print axioms broad_cases
end
end TriangleTree.Comparisons
