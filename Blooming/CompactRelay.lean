import CompactRelayReach
import Mathlib.SetTheory.Cardinal.Finite

noncomputable section
namespace FreeNet.CompactRelay
open scoped Classical

variable {E V : Type} [Fintype V] (G : Network E V)

theorem prev_inj : Function.Injective (prev G) := by
  rintro ⟨i,p⟩ ⟨k,q⟩ eq
  have e : i = k := congrArg Sigma.fst (Sum.inl.inj eq)
  subst k
  simpa [prev,Fin.ext_iff] using eq

theorem next_inj : Function.Injective (next G) := by
  rintro ⟨i,p⟩ ⟨k,q⟩ eq
  have e : i = k := congrArg Sigma.fst (Sum.inl.inj eq)
  subst k
  simpa [next,Fin.ext_iff] using eq

theorem exists_read {X : Type} (f : E → X) (g : Gate E) (x : X)
    (h : ((rename f g).band x).isSome) : ∃ i, x = f i ∧ (g.band i).isSome := by
  by_contra! hn
  cases g <;> simp only [rename,Gate.band] at h hn
  all_goals (try split_ifs at h) <;> simp_all
  all_goals grind

theorem original_row {i i' : E} {j k : V} (hj : ((G.gate j).band i).isSome)
    (hk : ((G.gate k).band i').isSome) (he : read G j i = read G k i') : j = k := by
  have e : i = i' := congrArg Sigma.fst (Sum.inl.inj he)
  subst i'
  exact row_inj G _ hj hk (by simpa [read] using he)

inductive Role : Edge G → Row G → Fin 3 → Prop
  | orig (i : E) (j : V) (used : ((G.gate j).band i).isSome) : Role (read G j i) (.inl j) 0
  | low (l : Link G) : Role (prev G l) (.inr (l,false)) 1
  | high (l : Link G) : Role (next G l) (.inr (l,false)) 2
  | pin (l : Link G) (b : Bool) : Role (.inr l) (.inr (l,b)) (if b then 1 else 0)

theorem role_unique {i i' : Edge G} {j k : Row G} {c c' : Fin 3}
    (h : Role G i j c) (h' : Role G i' k c') (he : i = i') (hc : c = c') : j = k := by
  cases h <;> cases h' <;> simp at hc ⊢
  all_goals first
    | exact original_row G (by assumption) (by assumption) he
    | exact prev_inj G he
    | exact next_inj G he
    | simp [read,prev,next] at he
  grind

theorem has_role {i : Edge G} {j : Row G}
    (h : (((net G).gate j).band i).isSome) : ∃ c, Role G i j c := by
  rcases j with j|⟨l,b⟩
  · obtain ⟨k,rfl,hk⟩ := exists_read (read G j) (G.gate j) i h
    exact ⟨_,.orig k j hk⟩
  · cases b
    · by_cases a : i = prev G l
      · subst i; exact ⟨_,.low l⟩
      by_cases d : i = next G l
      · subst i; exact ⟨_,.high l⟩
      by_cases e : i = .inr l
      · subst i; exact ⟨_,.pin l false⟩
      simp [net,Gate.band,a,d,e] at h
    · by_cases e : i = .inr l
      · subst i; exact ⟨_,.pin l true⟩
      simp [net,Gate.band,e] at h

theorem embed (i : Edge G) :
    Nonempty ({j // (((net G).gate j).band i).isSome} ↪ Fin 3) := by
  let c (j : {j // (((net G).gate j).band i).isSome}) := (has_role G j.property).choose
  refine ⟨⟨c,?_⟩⟩
  intro j k eq
  have hj : Role G i j.val (c j) := (has_role G j.property).choose_spec
  have hk : Role G i k.val (c k) := (has_role G k.property).choose_spec
  rw [eq] at hj
  exact Subtype.ext (role_unique G hj hk rfl rfl)

theorem degree (i : Edge G) :
    Nat.card {j // (((net G).gate j).band i).isSome} ≤ 3 := by
  obtain ⟨e⟩ := embed G i
  simpa [Nat.card_eq_fintype_card] using Nat.card_le_card_of_injective e e.injective

#print axioms degree
end FreeNet.CompactRelay
