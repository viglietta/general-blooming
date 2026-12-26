import RelayReach
import Mathlib.SetTheory.Cardinal.Finite

noncomputable section
namespace FreeNet.Relay
open scoped Classical

variable {E V : Type} [Fintype V] (G : Network E V)

theorem prev_inj : Function.Injective (prev (E:=E) (V:=V)) := by
  rintro ⟨i,p⟩ ⟨k,q⟩ eq
  simpa [prev,Fin.ext_iff] using eq

theorem next_inj : Function.Injective (next (E:=E) (V:=V)) := by
  rintro ⟨i,p⟩ ⟨k,q⟩ eq
  simpa [next,Fin.ext_iff] using eq

theorem exists_read {X : Type} (f : E → X) (g : Gate E) (x : X)
    (h : ((rename f g).band x).isSome) : ∃ i, x = f i := by
  by_contra! hn
  cases g <;> simp [rename,Gate.band,hn] at h

inductive Role : Edge E V → Row E V → Fin 3 → Prop
  | orig (i : E) (j : V) : Role (read G j i) (.inl j) 0
  | low (l : Link E V) : Role (prev l) (.inr (l,false)) 1
  | high (l : Link E V) : Role (next l) (.inr (l,false)) 2
  | pin (l : Link E V) (b : Bool) : Role (.inr l) (.inr (l,b)) (if b then 1 else 0)

theorem role_unique {i i' : Edge E V} {j k : Row E V} {c c' : Fin 3}
    (h : Role G i j c) (h' : Role G i' k c') (he : i = i') (hc : c = c') : j = k := by
  cases h <;> cases h' <;> simp [read,prev,next] at he hc ⊢
  · obtain ⟨rfl,e⟩ := he
    exact row_inj G _ e
  · exact prev_inj (by simp [prev,he])
  · exact next_inj (by simp [next,he])
  · grind

theorem has_role {i : Edge E V} {j : Row E V}
    (h : (((net G).gate j).band i).isSome) : ∃ c, Role G i j c := by
  rcases j with j|⟨l,b⟩
  · obtain ⟨k,rfl⟩ := exists_read (read G j) (G.gate j) i h
    exact ⟨_,.orig k j⟩
  · cases b
    · by_cases a : i = prev l
      · subst i; exact ⟨_,.low l⟩
      by_cases d : i = next l
      · subst i; exact ⟨_,.high l⟩
      by_cases e : i = .inr l
      · subst i; exact ⟨_,.pin l false⟩
      simp [net,Gate.band,a,d,e] at h
    · by_cases e : i = .inr l
      · subst i; exact ⟨_,.pin l true⟩
      simp [net,Gate.band,e] at h

theorem embed (i : Edge E V) :
    Nonempty ({j // (((net G).gate j).band i).isSome} ↪ Fin 3) := by
  let c (j : {j // (((net G).gate j).band i).isSome}) := (has_role G j.property).choose
  refine ⟨⟨c,?_⟩⟩
  intro j k eq
  have hj : Role G i j.val (c j) := (has_role G j.property).choose_spec
  have hk : Role G i k.val (c k) := (has_role G k.property).choose_spec
  rw [eq] at hj
  exact Subtype.ext (role_unique G hj hk rfl rfl)

theorem degree (i : Edge E V) :
    Nat.card {j // (((net G).gate j).band i).isSome} ≤ 3 := by
  obtain ⟨e⟩ := embed G i
  simpa [Nat.card_eq_fintype_card] using Nat.card_le_card_of_injective e e.injective

theorem edge_count [Fintype E] :
    Fintype.card (Edge E V) = Fintype.card E * (4*Fintype.card V+1) := by
  simp [Edge,Link,Slot]
  ring

theorem row_count [Fintype E] :
    Fintype.card (Row E V) = Fintype.card V + 4*Fintype.card E*Fintype.card V := by
  simp [Row,Link]
  ring

#print axioms degree
end FreeNet.Relay
