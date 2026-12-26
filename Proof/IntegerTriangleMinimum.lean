import IntegerTriangleAssignments

noncomputable section
namespace TriangleTree.Book.Jacket.Repaired
open Set Relation Growth Growth.Cover Output Casing
open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open Comparisons Comparisons.Wing FanSample
open Clear.Order.Layout (Tile)
open Blade.Joint (Corner)
open scoped Classical
set_option maxHeartbeats 390000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 100000

variable {k : ℕ} (I : SingleCut.Instance k)

abbrev Ear := (A I ⊕ B I) ⊕ Unit ⊕ Bool

def leave : Ear I → Wall I
  | .inl x => some (.inl (.inr x))
  | .inr (.inl _) => some (.inr (.inl (.inr (.inl ()))))
  | .inr (.inr false) => some (.inr (.inl (.inr (.inr false))))
  | .inr (.inr true) => some (.inr (.inr (.inr true)))

def into : Ear I → Wall I
  | .inl (.inl i) => some (.inl (.inl (.inl ⟨i,Fin.last _⟩)))
  | .inl (.inr j) => some (.inl (.inl (.inr ⟨j,Fin.last _⟩)))
  | .inr (.inl _) =>
    some (.inr (.inl (.inl ⟨Fintype.card (A I)-1,by have := left_size I; omega⟩)))
  | .inr (.inr false) => some (.inr (.inl (.inr (.inr true))))
  | .inr (.inr true) => none

def Compatible (r : Wall I → Bool) (lead : Piece I → Bool) :=
  ∀ p, endID I p (exchange (r p) (lead (owner I p))) = pick I (owner I p)

theorem distinct_ends (p : Wall I) : Function.Injective (endID I p) := by
  cases p
  · exact bridgeIDs_inj I
  exact rimIDs_inj I _

theorem optimal_assignment : Compatible I (flip I) (firstCover I) := newest I

theorem enter_off (e : Ear I) : flip I (into I e) = false := by
  rcases e with (i|j)|_|(_|_) <;> rfl

theorem leave_on (e : Ear I) : flip I (leave I e) = true := by
  rcases e with _|_|(_|_) <;> rfl

theorem common_owner (e : Ear I) : owner I (into I e) = owner I (leave I e) := by
  rcases e with (i|j)|_|(_|_)
  · rfl
  · rfl
  · have z : Fintype.card (A I) - 1 + 1 = Fintype.card (A I) := by have := left_size I; omega
    simp only [owner,into,leave,part,portL,ite_eq_left z]
  · rfl
  rfl

theorem conflicts {r : Wall I → Bool} {lead : Piece I → Bool} (h : Compatible I r lead)
    (e : Ear I) : r (into I e) ≠ r (leave I e) := by
  have v (p) : exchange (r p) (lead (owner I p)) =
      exchange (flip I p) (firstCover I (owner I p)) :=
    distinct_ends I p ((h p).trans (newest I p).symm)
  have a := v (into I e)
  have b := v (leave I e)
  intro eq
  rw [eq,enter_off,common_owner,b,leave_on] at a
  exact (show ∀ b, exchange true b ≠ exchange false b from by decide) _ a

theorem into_injective : Function.Injective (into I) := by
  rintro ((i|j)|_|(_|_)) ((i'|j')|_|(_|_)) <;> simp [into] <;> exact fun h _ => h

theorem leave_injective : Function.Injective (leave I) := by
  rintro (i|_|(_|_)) (j|_|(_|_)) <;> simp [leave]

theorem exact_count : Fintype.card {p // flip I p = true} =
    Fintype.card (A I) + Fintype.card (B I) + 3 := by
  let d : Ear I → {p // flip I p = true} := fun e => ⟨leave I e,leave_on I e⟩
  have a : Function.Injective d := fun _ _ h => leave_injective I (congrArg Subtype.val h)
  have b : Function.Surjective d := by
    rintro ⟨p,h⟩
    rcases p with _|((_ | j)|((i|(_|(_|_)))|(w|(_|_))))
    · cases h
    · cases h
    · exact ⟨.inl j,rfl⟩
    · cases h
    · exact ⟨.inr (.inl ()),rfl⟩
    · exact ⟨.inr (.inr false),rfl⟩
    · cases h
    · cases h
    · cases h
    exact ⟨.inr (.inr true),rfl⟩
  rw [← Fintype.card_congr (Equiv.ofBijective d ⟨a,b⟩)]
  simp [Ear]

theorem minimum {r : Wall I → Bool} {lead : Piece I → Bool} (h : Compatible I r lead) :
    Fintype.card {p // flip I p = true} ≤ Fintype.card {p // r p = true} := by
  let pick := fun e => if r (into I e) then into I e else leave I e
  have yes (e) : r (pick e) = true := by
    have u := conflicts I h e
    unfold pick
    split
    · assumption
    cases a : r (into I e) <;> cases b : r (leave I e) <;> simp_all
  have ne (e f) : into I e ≠ leave I f := by
    intro t
    have q := enter_off I e
    rw [t,leave_on] at q
    cases q
  let p : Ear I → {q // r q = true} := fun e => ⟨pick e,yes e⟩
  have inj : Function.Injective p := by
    intro a b h
    have t : pick a = pick b := congrArg Subtype.val h
    unfold pick at t
    split_ifs at t
    · exact into_injective I t
    · exact (ne a b t).elim
    · exact (ne b a t.symm).elim
    exact leave_injective I t
  have count : Fintype.card (Ear I) = Fintype.card (A I) + Fintype.card (B I) + 3 := by
    simp [Ear]
  rw [exact_count,← count]
  exact Fintype.card_le_of_injective p inj

#print axioms conflicts
#print axioms exact_count
#print axioms minimum

end TriangleTree.Book.Jacket.Repaired
end
