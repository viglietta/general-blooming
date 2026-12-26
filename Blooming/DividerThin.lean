import GuardPadding

noncomputable section
namespace FreeNet.Distributed.Twelve
open scoped Classical
open GuardSlots

def singleL (b : Box) : Prop := ∃ A B, b = some (A,B) ∧ B.lo = B.hi
def singleR (b : Box) : Prop := ∃ A B, b = some (A,B) ∧ A.lo = A.hi

def cheap {α : Type} (s : Finset α) (p : α → Prop) : Prop :=
  s.card ≤ 3 ∨ (s.card ≤ 4 ∧ ∃ a b, a ≠ b ∧ p a ∧ p b)

theorem cheap.four {α : Type} {s : Finset α} {p : α → Prop} (h : cheap s p) : s.card ≤ 4 :=
  h.elim (fun a => a.trans (by decide)) And.left

section
variable {E V : Type} [Fintype E] [Fintype V] [FreeNet.SerialTag E] [FreeNet.SerialTag V] (G : Network E V) (j₀ : V) (key : E)
def left (l : L (X E V)) := cheap (used G j₀ key l) (fun k => singleL (rect G j₀ key l k))
def right (k : R (Y E V)) := cheap (rightUsed G j₀ key k) (fun l => singleR (rect G j₀ key l k))

theorem left_stage (p : Option E × Bool) : left G j₀ key (GuardSlots.stageL p) := by
  obtain ⟨z,c⟩ := p
  let i := slot (z.map (Sum.inl (β:=V)))
  refine .inr ⟨(Finset.mem_filter.mp (stageL_good G j₀ key z c)).2,
    .b (.inr (i,false)), .b (.inr (i,true)),by simp,?_,?_⟩
  all_goals
    refine ⟨full,wall c,?_,by cases c <;> rfl⟩
    simp [rect,GuardSlots.stageL,i]

theorem right_stage (p : Option V × Bool) : right G j₀ key (GuardSlots.stageR p) := by
  obtain ⟨z,c⟩ := p
  let i := slot (z.map (Sum.inr (α:=E)))
  refine .inr ⟨(Finset.mem_filter.mp (stageR_good G j₀ key z c)).2,?_⟩
  by_cases t : i.val = last E V
  · refine ⟨.v,.w,by simp,?_,?_⟩
    all_goals
      refine ⟨wall c,full,?_,by cases c <;> rfl⟩
      simp only [GuardSlots.stageR,rect,show (slot (z.map (Sum.inr (α:=E)))).val = last E V from t,ite_true]
  let k : Index E V := ⟨i.val+1, by have := i.isLt; omega⟩
  have ne : k ≠ i := fun e => (show i.val + 1 ≠ i.val by omega) (congrArg Fin.val e)
  refine ⟨.x (.inr (k,false)),.x (.inr (k,true)),by simp,?_,?_⟩
  all_goals
    refine ⟨wall c,full,?_,by cases c <;> rfl⟩
    simp only [GuardSlots.stageR,rect,show slot (z.map (Sum.inr (α:=E))) = i from rfl,ite_eq_right ne,
      show k.val = i.val+1 from rfl,ite_true]
end

section
open GuardPadding
variable {E V : Type} [Fintype E] [Fintype V] [FreeNet.SerialTag E] [FreeNet.SerialTag V] (G : Network E V) (j₀ : V) (key : E)
    (p q : ℕ)
abbrev extraL (i : Fin p) : L (X (E ⊕ Fin p) (V ⊕ Fin q)) := .x (.inl (.inr i))
abbrev extraR (j : Fin q) : R (Y (E ⊕ Fin p) (V ⊕ Fin q)) := .b (.inl (.inr j))

theorem extra_left (i : Fin p) :
    left (net G p q) (.inl j₀) (.inl key) (extraL p q i) := by
  let k := index (Sum.inl (β:=V ⊕ Fin q) (Sum.inr (α:=E) i))
  let a : R (Y (E ⊕ Fin p) (V ⊕ Fin q)) := .b (.inr (k,false))
  let b : R (Y (E ⊕ Fin p) (V ⊕ Fin q)) := .b (.inr (k,true))
  apply Or.inl
  have sm : ({a,b} : Finset _).card ≤ 3 :=
    (Finset.card_insert_le _ _).trans (by simp)
  refine (Finset.card_le_card ?_).trans sm
  intro target hw
  have h := (Finset.mem_filter.mp hw).2
  rcases target with ((j|j)|⟨l,c⟩)|_|_|_
  · simp only [rect,net,Option.isSome_map] at h
    obtain ⟨_,he,_⟩ := CompactRelay.exists_read _ _ _ h
    contradiction
  · simp [rect,net,Gate.band] at h
  · cases c <;> simp [rect] at h <;> simp [a,b,k,h]
  all_goals simp [rect] at h

theorem extra_right (j : Fin q) :
    right (net G p q) (.inl j₀) (.inl key) (extraR p q j) := by
  let k := index (Sum.inr (α:=E ⊕ Fin p) (Sum.inr (α:=V) j))
  let a : L (X (E ⊕ Fin p) (V ⊕ Fin q)) := .x (.inr (k,false))
  let b : L (X (E ⊕ Fin p) (V ⊕ Fin q)) := .x (.inr (k,true))
  apply Or.inl
  have sm : ({a,b} : Finset _).card ≤ 3 :=
    (Finset.card_insert_le _ _).trans (by simp)
  refine (Finset.card_le_card ?_).trans sm
  intro target hw
  have h := (Finset.mem_filter.mp hw).2
  rcases target with (i|⟨l,c⟩)|_|_|_|_|_
  · simp [rect,net,Gate.band] at h
  · cases c <;> simp [rect] at h <;> simp [a,b,k,h]
  all_goals simp [rect] at h

end
#print axioms left_stage
#print axioms right_stage
#print axioms extra_left
#print axioms extra_right
end FreeNet.Distributed.Twelve
