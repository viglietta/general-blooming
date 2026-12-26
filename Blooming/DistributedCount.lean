import DistributedBoxes
import SparseIncidenceBounds

namespace FreeNet.Distributed
noncomputable section
open Set
open scoped Classical
variable {E V : Type} [Fintype E] [Fintype V] [FreeNet.SerialTag E] [FreeNet.SerialTag V]

private theorem plus {α : Type} (x : α) (s : Set α) :
    (insert x s).ncard ≤ s.ncard + 1 := ncard_insert_le x s

private theorem pack {α β : Type} [Finite α] [Finite β] {p : α → Prop}
    (a b c : α) (f : β → α) (S : Set β) (hs : S.ncard ≤ 2)
    (h : ∀ x, p x → x = a ∨ x = b ∨ x = c ∨ ∃ y ∈ S, f y = x) :
    Nat.card (Subtype p) ≤ 5 := by
  let T := f '' S
  have u : T.ncard ≤ S.ncard := ncard_image_le
  have v : {x | p x} ⊆ insert a (insert b (insert c T)) := fun x hx => h x hx
  have z := ncard_le_ncard v
  rw [← Nat.card_coe_set_eq] at z
  apply z.trans
  have := plus a (insert b (insert c T))
  have := plus b (insert c T)
  have := plus c T
  omega

private theorem five {α : Type} [Finite α] {p : α → Prop} (a b c d e : α)
    (h : ∀ x, p x → x = a ∨ x = b ∨ x = c ∨ x = d ∨ x = e) :
    Nat.card (Subtype p) ≤ 5 := by
  apply pack a b c id {d,e} (by simpa using plus d {e})
  simpa using h

private theorem four_extra {α : Type} [Finite α] {p : α → Prop} (a b c d : α)
    (q : α → Prop) (hq : ∀ x y, q x → q y → x = y)
    (h : ∀ x, p x → x = a ∨ x = b ∨ x = c ∨ x = d ∨ q x) :
    Nat.card (Subtype p) ≤ 5 := by
  by_cases t : ∃ x, q x
  · obtain ⟨e,he⟩ := t
    apply five a b c d e
    exact fun x hx => (h x hx).imp_right fun v => v.imp_right fun w =>
      w.imp_right fun r => r.imp_right fun u => hq x e u he
  · apply five a b c d d
    intro x hx
    have := h x hx
    grind

variable (G : Network E V) (j₀ : V) (key : E)
abbrev Across (l : L (X E V)) := {k // (rect G j₀ key l k).isSome = true}
abbrev Along (k : R (Y E V)) := {l // (rect G j₀ key l k).isSome = true}

private theorem ordinary_left (i : E)
    (h : Nat.card {j // ((G.gate j).band i).isSome = true} ≤ 2) :
    Nat.card (Across G j₀ key (.x (.inl i))) ≤ 5 := by
  let S := {j | ((G.gate j).band i).isSome = true}
  apply pack .g (.b (.inr (index (.inl i),false))) (.b (.inr (index (.inl i),true)))
    (fun j => .b (.inl j)) S (by rw [← Nat.card_coe_set_eq]; exact h)
  rintro (j|_|_|_) hx
  · rcases j with j|⟨l,b⟩
    · exact .inr (.inr (.inr ⟨j,by simpa [S,rect] using hx,rfl⟩))
    · cases b <;> simp [rect] at hx ⊢ <;> grind
  all_goals simp [rect] at hx ⊢

private theorem ordinary_right (j : V) (hu : ∃ i, G.gate j₀ = .unary i) :
    Nat.card (Along G j₀ key (.b (.inl j))) ≤ 5 := by
  let a : L (X E V) := .x (.inr (index (.inr j),false))
  let b : L (X E V) := .x (.inr (index (.inr j),true))
  by_cases e : j = j₀
  · obtain ⟨i,hi⟩ := hu
    subst j
    apply five a b .s .t (.x (.inl i))
    rintro ((i'|⟨k,c⟩)|_|_|_|_|_) h
    · by_cases eq : i' = i <;> simp [rect,hi,Gate.band,eq] at h ⊢
    · cases c <;> simp [rect,a,b] at h ⊢ <;> grind
    all_goals simp [rect] at h ⊢
  let S := (G.gate j).support
  let f : E → L (X E V) := fun i => .x (.inl i)
  let T := f '' S
  have u : T.ncard ≤ S.ncard := ncard_image_le
  have sub : {l | (rect G j₀ key l (.b (.inl j))).isSome = true} ⊆ insert a (insert b T) := by
    rintro ((i|⟨k,c⟩)|_|_|_|_|_) h
    · exact .inr (.inr ⟨i,by simpa [S,Gate.support,rect] using h,rfl⟩)
    · cases c <;> simp [rect,a,b] at h ⊢ <;> grind
    all_goals simp [rect,e] at h
  have w := (G.gate j).support_size.2
  have := plus a (insert b T)
  have := plus b T
  have h := ncard_le_ncard sub
  rw [← Nat.card_coe_set_eq] at h
  exact h.trans (by unfold S at u; omega)

private theorem left_stage (k : Index E V) (c : Bool) :
    Nat.card (Across G j₀ key (.x (.inr (k,c)))) ≤ 5 := by
  let prev : Index E V := ⟨k.val - 1,by omega⟩
  let a : R (Y E V) := if k.val = 0 then .p else .b (.inr (prev,false))
  let b : R (Y E V) := if k.val = 0 then .q else .b (.inr (prev,true))
  refine four_extra a b (.b (.inr (k,false))) (.b (.inr (k,true)))
    (fun x => ∃ j, x = .b (.inl j) ∧ k = index (.inr j)) ?_ ?_
  · rintro _ _ ⟨i,rfl,h⟩ ⟨j,rfl,u⟩
    obtain rfl := Sum.inr.inj (index_inj (h.symm.trans u))
    rfl
  rintro ((j|⟨l,d⟩)|_|_|_) h
  · simp [rect] at h ⊢
    grind
  · by_cases e : k = l
    · subst l; cases d <;> simp
    have ht : k.val = l.val + 1 := by simpa [rect,e] using h
    have hn : k.val ≠ 0 := by omega
    have he : l = prev := Fin.ext (by change l.val = k.val-1; omega)
    subst l
    cases d <;> simp only [a,b,ite_eq_right hn] <;> simp
  all_goals simp [rect,a,b] at h ⊢
  all_goals grind

private theorem right_stage (k : Index E V) (c : Bool) :
    Nat.card (Along G j₀ key (.b (.inr (k,c)))) ≤ 5 := by
  let next : Index E V := ⟨min (k.val+1) (last E V),by omega⟩
  let a : L (X E V) := if k.val = last E V then .v else .x (.inr (next,false))
  let b : L (X E V) := if k.val = last E V then .w else .x (.inr (next,true))
  refine four_extra a b (.x (.inr (k,false))) (.x (.inr (k,true)))
    (fun x => ∃ i, x = .x (.inl i) ∧ k = index (.inl i)) ?_ ?_
  · rintro _ _ ⟨i,rfl,h⟩ ⟨j,rfl,u⟩
    obtain rfl := Sum.inl.inj (index_inj (h.symm.trans u))
    rfl
  rintro ((i|⟨l,d⟩)|_|_|_|_|_) h
  · simp [rect] at h ⊢
    grind
  · by_cases e : l = k
    · subst l; cases d <;> simp
    have ht : l.val = k.val + 1 := by simpa [rect,e] using h
    have hn : k.val ≠ last E V := by omega
    have he : l = next := Fin.ext (by change l.val = min (k.val+1) (last E V); omega)
    subst l
    cases d <;> simp only [a,b,ite_eq_right hn] <;> simp
  all_goals simp [rect,a,b] at h ⊢
  all_goals grind

theorem across_bound
    (hd : ∀ i, Nat.card {j // ((G.gate j).band i).isSome = true} ≤ 2)
    (l : L (X E V)) : Nat.card (Across G j₀ key l) ≤ 5 := by
  let z : Index E V := ⟨last E V,by omega⟩
  rcases l with (i|⟨k,c⟩)|_|_|_|_|_
  · exact ordinary_left G j₀ key i (hd i)
  · exact left_stage G j₀ key k c
  case s | t | u =>
    apply five .g .p .q (.b (.inl j₀)) .p
    rintro ((j|⟨k,b⟩)|_|_|_) h <;> simp [rect] at h ⊢ <;> grind
  case v | w =>
    apply five .g .p .q (.b (.inr (z,false))) (.b (.inr (z,true)))
    rintro ((j|⟨k,b⟩)|_|_|_) h <;> simp [rect] at h ⊢
    have e : k = z := Fin.ext (by simpa [z,last] using h)
    cases b <;> simp [e]

theorem along_bound (hu : ∃ i, G.gate j₀ = .unary i)
    (k : R (Y E V)) : Nat.card (Along G j₀ key k) ≤ 5 := by
  let z : Index E V := ⟨0,by omega⟩
  rcases k with (j|⟨k,c⟩)|_|_|_
  · exact ordinary_right G j₀ key j hu
  · exact right_stage G j₀ key k c
  · apply five .s .t .u (.x (.inl key)) .v
    rintro ((i|⟨l,b⟩)|_|_|_|_|_) h <;> simp [rect] at h ⊢
    grind
  all_goals
    apply five .s .t .u (.x (.inr (z,false))) (.x (.inr (z,true)))
    rintro ((i|⟨l,b⟩)|_|_|_|_|_) h <;> simp [rect,-Fin.val_eq_zero_iff] at h ⊢
    have e : l = z := Fin.ext h
    cases b <;> simp [e]

#print axioms across_bound
#print axioms along_bound
end
end FreeNet.Distributed
