import ForkRelayReach
import CompactRelay

noncomputable section
namespace FreeNet.ForkRelay
open scoped Classical
variable {E V : Type} [Fintype V] [FreeNet.SerialTag V] (G : Network E V)

theorem original_row {i i' : E} {j k : V} (hj : ((G.gate j).band i).isSome)
    (hk : ((G.gate k).band i').isSome)
    (he : (⟨i,slot G j i hj⟩ : Link G) = ⟨i',slot G k i' hk⟩) : j = k := by
  have e : i = i' := congrArg Sigma.fst he
  subst i'
  exact row_inj G _ hj hk (by simpa using he)

theorem branch_sign (i : E) (j : V) (h : ((G.gate j).band i).isSome) :
    G.pos j i ≠ decide (¬early G ⟨i,slot G j i h⟩) := by
  cases e : G.pos j i <;> simp [early_slot,e]

inductive Role : Edge G → Row G → Bool → Prop
  | orig (i : E) (j : V) (h : ((G.gate j).band i).isSome) :
      Role (.inr ⟨i,slot G j i h⟩) (.inl j) (G.pos j i)
  | low (l : Link G) : Role (prev G l) (.inr l) false
  | high (l : Link G) : Role (next G l) (.inr l) true
  | branch (l : Link G) : Role (.inr l) (.inr l) (decide (¬early G l))

theorem role_unique {i i' : Edge G} {j k : Row G} {c c' : Bool}
    (h : Role G i j c) (h' : Role G i' k c') (he : i = i') (hc : c = c') : j = k := by
  cases h <;> cases h'
  all_goals simp only [reduceCtorEq,Sum.inr.injEq,Sum.inl.injEq] at hc ⊢
  all_goals first
    | exact original_row G (by assumption) (by assumption) (Sum.inr.inj he)
    | exact CompactRelay.prev_inj G he
    | exact CompactRelay.next_inj G he
    | exact Sum.inr.inj he
    | simp only [prev,next,CompactRelay.prev,CompactRelay.next,Sum.inr.injEq,
        reduceCtorEq] at he
  · rw [← he] at hc
    exact (branch_sign G _ _ _ hc).elim
  · rw [he] at hc
    exact (branch_sign G _ _ _ hc.symm).elim

theorem has_role {i : Edge G} {j : Row G}
    (h : (((net G).gate j).band i).isSome) : Role G i j ((net G).pos j i) := by
  rcases j with j|l
  · obtain ⟨k,rfl,hk⟩ := CompactRelay.exists_read (read G j) (G.gate j) i h
    rw [read,dite_eq_left hk]
    exact .orig k j hk
  · have hd : prev G l ≠ next G l := CompactRelay.diff G l
    by_cases a : i = prev G l
    · subst i
      have e : (net G).pos (.inr l) (prev G l) = false := by simp [net,hd]
      rw [e]
      exact .low l
    by_cases d : i = next G l
    · subst i
      have e : (net G).pos (.inr l) (next G l) = true := by simp [net,hd.symm]
      rw [e]
      exact .high l
    by_cases e : i = .inr l
    · subst i
      have eq : (net G).pos (.inr l) (.inr l) = decide (¬early G l) := by
        by_cases b : early G l <;> simp [net,b,a,d]
      rw [eq]
      exact .branch l
    by_cases b : early G l <;> simp [net,b,Gate.band,a,d,e] at h

theorem sign_inj (i : Edge G) : Function.Injective
    (fun j : {j // (((net G).gate j).band i).isSome} => (net G).pos j.val i) :=
  fun j k eq => Subtype.ext (role_unique G (has_role G j.property) (has_role G k.property) rfl eq)

theorem opposite (i : Edge G) {j k : Row G} (hj : (((net G).gate j).band i).isSome)
    (hk : (((net G).gate k).band i).isSome) (ne : j ≠ k) :
    (net G).pos j i ≠ (net G).pos k i :=
  fun eq => ne (role_unique G (has_role G hj) (has_role G hk) rfl eq)

theorem embed (i : Edge G) :
    Nonempty ({j // (((net G).gate j).band i).isSome} ↪ Fin 2) := by
  let e : Bool ≃ Fin 2 := Fintype.equivFinOfCardEq Fintype.card_bool
  exact ⟨⟨_,e.injective.comp (sign_inj G i)⟩⟩

theorem degree (i : Edge G) :
    Nat.card {j // (((net G).gate j).band i).isSome} ≤ 2 := by
  obtain ⟨e⟩ := embed G i
  simpa [Nat.card_eq_fintype_card] using Nat.card_le_card_of_injective e e.injective

#print axioms opposite
#print axioms degree
end FreeNet.ForkRelay
