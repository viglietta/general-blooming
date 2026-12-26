import GuardSlotsAllocation

noncomputable section
namespace FreeNet.Distributed.GuardSlots
open scoped Classical

variable {E V : Type} [Fintype E] [Fintype V] [FreeNet.SerialTag E] [FreeNet.SerialTag V]
    {G : Network E V} {j₀ : V} {key : E} {q : ℕ}

namespace Plan
variable (P : Plan G j₀ key q)

def guard (l : L (X E V)) (k : R (Y E V)) : Prop :=
  ∃ i c, P.left (i,c) = l ∧
    (P.right (i.castSucc,c) = k ∨ P.right (i.succ,c) = k)

def cells : Finset (L (X E V) × R (Y E V)) :=
  Finset.univ.filter fun x => P.guard x.1 x.2

def totalL (l : L (X E V)) : Finset (R (Y E V)) :=
  used G j₀ key l ∪ Finset.univ.filter (P.guard l)

def totalR (k : R (Y E V)) : Finset (L (X E V)) :=
  rightUsed G j₀ key k ∪ Finset.univ.filter (fun l => P.guard l k)

theorem unused {l k} (h : P.guard l k) : rect G j₀ key l k = none := by
  obtain ⟨i,c,rfl,e|e⟩ := h
  · rw [← e]; exact P.incoming _ _
  · rw [← e]; exact P.outgoing _ _

def entry (p : (Fin q × Bool) × Bool) : L (X E V) × R (Y E V) :=
  (P.left p.1,
    P.right (if p.2 then p.1.1.succ else p.1.1.castSucc,p.1.2))

theorem entry_inj : Function.Injective P.entry := by
  rintro ⟨u,c⟩ ⟨v,d⟩ h
  have h₁ : P.left u = P.left v := congrArg Prod.fst h
  obtain rfl := P.left.injective h₁
  have h₂ := P.right.injective (congrArg Prod.snd h)
  have h₃ := congrArg (fun x : Fin (q+1) × Bool => x.1.val) h₂
  cases c <;> cases d
  · rfl
  · change u.1.val = u.1.val+1 at h₃; omega
  · change u.1.val+1 = u.1.val at h₃; omega
  · rfl

theorem cell_count : P.cells.card = 4*q := by
  have eq : P.cells = Finset.univ.image P.entry := by
    ext ⟨l,k⟩
    simp only [cells,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_image]
    constructor
    · rintro ⟨i,c,rfl,e|e⟩
      · exact ⟨((i,c),false),Prod.ext rfl e⟩
      · exact ⟨((i,c),true),Prod.ext rfl e⟩
    · rintro ⟨⟨⟨i,c⟩,d⟩,e⟩
      refine ⟨i,c,congrArg Prod.fst e,?_⟩
      cases d
      · exact .inl (congrArg Prod.snd e)
      · exact .inr (congrArg Prod.snd e)
  rw [eq,Finset.card_image_of_injective _ P.entry_inj]
  simp [Fintype.card_prod]
  omega

private theorem at_most_two {A : Type} {s : Finset A} (a b : A)
    (h : ∀ x ∈ s, x = a ∨ x = b) : s.card ≤ 2 := by
  have sub : s ⊆ ({a,b} : Finset A) := fun x hx => by simpa using h x hx
  have z := Finset.card_insert_le a ({b} : Finset A)
  exact (Finset.card_le_card sub).trans (by simpa using z)

theorem guardsL (p : Fin q × Bool) :
    (Finset.univ.filter (P.guard (P.left p))).card ≤ 2 := by
  apply at_most_two (P.right (p.1.castSucc,p.2)) (P.right (p.1.succ,p.2))
  intro k hk
  obtain ⟨i,c,e,u|u⟩ := (Finset.mem_filter.mp hk).2
  · obtain rfl := P.left.injective e
    exact .inl u.symm
  · obtain rfl := P.left.injective e
    exact .inr u.symm

theorem guardsR (p : Fin (q+1) × Bool) :
    (Finset.univ.filter (fun l => P.guard l (P.right p))).card ≤ 2 := by
  apply at_most_two (P.left (nearIndex P.positive p.1,p.2))
    (P.left (prevIndex P.positive p.1,p.2))
  intro l hl
  obtain ⟨i,c,rfl,u|u⟩ := (Finset.mem_filter.mp hl).2
  · obtain rfl := P.right.injective u
    left; simp
  · obtain rfl := P.right.injective u
    right; simp

theorem six_left (hd : ∀ i, Nat.card {j // ((G.gate j).band i).isSome} ≤ 2)
    (l : L (X E V)) : (P.totalL l).card ≤ 6 := by
  by_cases h : ∃ p, P.left p = l
  · obtain ⟨p,rfl⟩ := h
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add (P.leftCost p) (P.guardsL p))
  have no : Finset.univ.filter (P.guard l) = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro k hk
    obtain ⟨i,c,e,_⟩ := (Finset.mem_filter.mp hk).2
    exact h ⟨(i,c),e⟩
  rw [totalL,no,Finset.union_empty]
  exact (used_card G j₀ key hd l).trans (by decide)

theorem six_right (hu : ∃ i, G.gate j₀ = .unary i)
    (k : R (Y E V)) : (P.totalR k).card ≤ 6 := by
  by_cases h : ∃ p, P.right p = k
  · obtain ⟨p,rfl⟩ := h
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add (P.rightCost p) (P.guardsR p))
  have no : Finset.univ.filter (fun l => P.guard l k) = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro l hl
    obtain ⟨i,c,_,e|e⟩ := (Finset.mem_filter.mp hl).2
    · exact h ⟨_,e⟩
    · exact h ⟨_,e⟩
  rw [totalR,no,Finset.union_empty]
  exact (rightUsed_card G j₀ key hu k).trans (by decide)

end Plan

theorem fourteen (G : Network E V) (j₀ : V) (key : E) {b : ℕ}
    (hb : 27 ≤ b) (he : Fintype.card E = b) (hv : Fintype.card V = b + 20)
    (hd : ∀ i, Nat.card {j // ((G.gate j).band i).isSome} ≤ 2)
    (hu : ∃ i, G.gate j₀ = .unary i) :
    ∃ P : Plan G j₀ key (b+14),
      P.cells.card = 4*(b+14) ∧
      (∀ l k, P.guard l k → rect G j₀ key l k = none) ∧
      (∀ l, (P.totalL l).card ≤ 6 ∧ 2 + 2*(P.totalL l).card ≤ 14) ∧
      (∀ k, (P.totalR k).card ≤ 6 ∧ 2 + 2*(P.totalR k).card ≤ 14) := by
  obtain ⟨P⟩ := allocate G j₀ key hb he hv hd
  refine ⟨P,P.cell_count,fun _ _ => P.unused,?_,?_⟩
  · intro l; have h := P.six_left hd l; omega
  · intro k; have h := P.six_right hu k; omega

#print axioms Plan.cell_count
#print axioms Plan.six_left
#print axioms Plan.six_right
#print axioms fourteen
end FreeNet.Distributed.GuardSlots
