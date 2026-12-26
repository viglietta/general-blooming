import SparseIncidence

namespace FreeNet
noncomputable section
open Set
variable {E V : Type}

private theorem insert_two {α : Type} (x y : α) (T : Set α) :
    (insert x (insert y T)).ncard ≤ T.ncard + 2 := by
  have := ncard_insert_le x (insert y T)
  have := ncard_insert_le y T
  omega

private theorem insert_three {α : Type} (x y z : α) (T : Set α) :
    (insert x (insert y (insert z T))).ncard ≤ T.ncard + 3 := by
  have := ncard_insert_le x (insert y (insert z T))
  have := insert_two y z T
  omega

namespace Gate

def support (g : Gate E) : Set E := {i | (g.band i).isSome = true}

theorem support_unary (i : E) : (Gate.unary i).support = {i} := by
  classical
  ext a
  by_cases h : a = i <;> simp [support,band,h]

theorem support_size (g : Gate E) : g.support.Finite ∧ g.support.ncard ≤ 3 := by
  classical
  have aux : ∀ a b c : E, ∀ S : Set E, S ⊆ {a,b,c} → S.Finite ∧ S.ncard ≤ 3 := by
    intro a b c S hs
    refine ⟨(((finite_singleton c).insert b).insert a).subset hs,(ncard_le_ncard hs).trans ?_⟩
    simpa using insert_two a b {c}
  cases g with
  | idle => simp [support,band]
  | unary i => simp [support_unary]
  | both a b c =>
    apply aux a b c
    intro i hi
    simp only [support,mem_ofPred_eq,band] at hi
    split_ifs at hi <;> grind
  | any a b c =>
    apply aux a b c
    intro i hi
    simp only [support,mem_ofPred_eq,band] at hi
    split_ifs at hi <;> grind

end Gate

namespace Network
variable (G : Network E V)

theorem rowsAt_aux (j₀ : V) (l : L E) (T : Set V) (ht : T.Finite)
    (h : ∀ j, (G.rect j₀ l (.b j)).isSome = true → j ∈ T) :
    Nat.card (G.rowsAt j₀ l) ≤ T.ncard + 3 := by
  have hs : {k | (G.rect j₀ l k).isSome = true} ⊆
      insert R.g (insert R.p (insert R.q (R.b '' T))) := by
    rintro (j|_|_|_) he
    · exact .inr (.inr (.inr ⟨j,h j he,rfl⟩))
    · exact .inl rfl
    · exact .inr (.inl rfl)
    · exact .inr (.inr (.inl rfl))
  change Nat.card ↥{k | (G.rect j₀ l k).isSome = true} ≤ _
  rw [Nat.card_coe_set_eq]
  exact ((ncard_le_ncard hs ((((ht.image R.b).insert R.q).insert R.p).insert R.g)).trans
    (insert_three _ _ _ _)).trans (Nat.add_le_add_right (ncard_image_le ht) _)

theorem rowsAt_le [Finite V] (j₀ : V)
    (h : ∀ i, Nat.card {j // ((G.gate j).band i).isSome = true} ≤ 3)
    (l : L E) (hv : l ≠ .v) (hw : l ≠ .w) : Nat.card (G.rowsAt j₀ l) ≤ 6 := by
  classical
  cases l with
  | v => exact (hv rfl).elim
  | w => exact (hw rfl).elim
  | x i =>
    let T := {j | ((G.gate j).band i).isSome = true}
    have ht : T.ncard ≤ 3 := by rw [← Nat.card_coe_set_eq]; exact h i
    refine (G.rowsAt_aux j₀ (.x i) T (Set.toFinite _) ?_).trans (Nat.add_le_add_right ht _)
    intro j he
    simpa [T,rect] using he
  | s | t | u =>
    refine (G.rowsAt_aux j₀ _ {j₀} (finite_singleton _) ?_).trans (by simp)
    intro j he
    by_cases hj : j = j₀ <;> simp [hj,rect] at he ⊢

theorem colsAt_other (j₀ j : V) (hj : j ≠ j₀) :
    Nat.card (G.colsAt j₀ (.b j)) ≤ 5 := by
  classical
  let T := (G.gate j).support
  obtain ⟨ht,hb⟩ := (G.gate j).support_size
  have hs : {l | (G.rect j₀ l (.b j)).isSome = true} ⊆
      insert L.v (insert L.w (L.x '' T)) := by
    rintro (i|_|_|_|_|_) he
    · refine .inr (.inr ⟨i,?_,rfl⟩)
      simpa [T,Gate.support,rect] using he
    all_goals simp [rect,hj] at he ⊢
  change Nat.card ↥{l | (G.rect j₀ l (.b j)).isSome = true} ≤ _
  rw [Nat.card_coe_set_eq]
  exact ((ncard_le_ncard hs (((ht.image L.x).insert L.w).insert L.v)).trans
    (insert_two _ _ _)).trans (Nat.add_le_add_right ((ncard_image_le ht).trans hb) _)

theorem colsAt_special (j₀ : V) :
    Nat.card (G.colsAt j₀ (.b j₀)) ≤ (G.gate j₀).support.ncard + 4 := by
  let T := (G.gate j₀).support
  have ht := (G.gate j₀).support_size.1
  have hs : {l | (G.rect j₀ l (.b j₀)).isSome = true} ⊆
      insert L.s (insert L.t (insert L.v (insert L.w (L.x '' T)))) := by
    rintro (i|_|_|_|_|_) he
    · refine .inr (.inr (.inr (.inr ⟨i,?_,rfl⟩)))
      simpa [T,Gate.support,rect] using he
    all_goals simp [rect] at he ⊢
  change Nat.card ↥{l | (G.rect j₀ l (.b j₀)).isSome = true} ≤ _
  rw [Nat.card_coe_set_eq]
  have h := ncard_le_ncard hs (((((ht.image L.x).insert L.w).insert L.v).insert L.t).insert L.s)
  have h1 := insert_two L.s L.t (insert L.v (insert L.w (L.x '' T)))
  have h2 := insert_two L.v L.w (L.x '' T)
  have h3 : (L.x '' T).ncard ≤ (G.gate j₀).support.ncard := ncard_image_le ht
  omega

theorem colsAt_le (j₀ : V) (k : R V) (hg : k ≠ .g) (hp : k ≠ .p) (hq : k ≠ .q) :
    Nat.card (G.colsAt j₀ k) ≤ 7 := by
  cases k with
  | b j =>
    by_cases hj : j = j₀
    · subst j
      exact (G.colsAt_special j₀).trans (Nat.add_le_add_right (G.gate j₀).support_size.2 _)
    · exact (G.colsAt_other j₀ j hj).trans (by decide)
  | g => exact (hg rfl).elim
  | p => exact (hp rfl).elim
  | q => exact (hq rfl).elim

theorem colsAt_sharp (j₀ : V) (h : ∃ i, G.gate j₀ = .unary i)
    (k : R V) (hg : k ≠ .g) (hp : k ≠ .p) (hq : k ≠ .q) :
    Nat.card (G.colsAt j₀ k) ≤ 5 := by
  cases k with
  | b j =>
    by_cases hj : j = j₀
    · subst j
      obtain ⟨i,hi⟩ := h
      exact (G.colsAt_special j₀).trans (by simp [hi,Gate.support_unary])
    · exact G.colsAt_other j₀ j hj
  | g => exact (hg rfl).elim
  | p => exact (hp rfl).elim
  | q => exact (hq rfl).elim

theorem testedAt_le [Finite V] (j₀ : V)
    (h : ∀ i, Nat.card {j // ((G.gate j).band i).isSome = true} ≤ 3)
    (x : L E ⊕ R V) (hx : x ∉ badLabels E V) : G.testedAt j₀ x ≤ 7 := by
  cases x with
  | inl l =>
    simp only [badLabels_left,not_or] at hx
    exact (G.rowsAt_le j₀ h l hx.1 hx.2).trans (by decide)
  | inr k =>
    simp only [badLabels_right,not_or] at hx
    exact G.colsAt_le j₀ k hx.1 hx.2.1 hx.2.2

theorem testedAt_sharp [Finite V] (j₀ : V)
    (h : ∀ i, Nat.card {j // ((G.gate j).band i).isSome = true} ≤ 3)
    (h₀ : ∃ i, G.gate j₀ = .unary i)
    (x : L E ⊕ R V) (hx : x ∉ badLabels E V) : G.testedAt j₀ x ≤ 6 := by
  cases x with
  | inl l =>
    simp only [badLabels_left,not_or] at hx
    exact G.rowsAt_le j₀ h l hx.1 hx.2
  | inr k =>
    simp only [badLabels_right,not_or] at hx
    exact (G.colsAt_sharp j₀ h₀ k hx.1 hx.2.1 hx.2.2).trans (by decide)

#print axioms testedAt_sharp
#print axioms testedAt_le
end Network
end
end FreeNet
