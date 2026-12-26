import DividerThin

noncomputable section
namespace FreeNet.Distributed.Twelve
open scoped Classical
open GuardSlots GuardPadding

private theorem supply {A B C : Type} [Fintype A] [Fintype B] [Fintype C]
    (f : A → C) (g : B → C) (hf : Function.Injective f) (hg : Function.Injective g)
    (diff : ∀ i j, f i ≠ g j)
    (P : C → Prop) (hp : ∀ i, P (f i)) (hq : ∀ j, P (g j)) :
    Fintype.card A + Fintype.card B ≤ (Finset.univ.filter P).card := by
  let z : A ⊕ B → C := Sum.elim f g
  have inj : Function.Injective z := by
    rintro (a|b) (i|j) h
    · exact congrArg Sum.inl (hf h)
    · exact (diff a j h).elim
    · exact (diff i b h.symm).elim
    · exact congrArg Sum.inr (hg h)
  have sub : Finset.univ.image z ⊆ Finset.univ.filter P := by
    intro x hx
    obtain ⟨a|b,_,rfl⟩ := Finset.mem_image.mp hx
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hp a⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hq b⟩
  have := Finset.card_le_card sub
  rwa [Finset.card_image_of_injective _ inj,Finset.card_univ,Fintype.card_sum] at this

section
variable {E V : Type} [Fintype E] [Fintype V] [FreeNet.SerialTag E] [FreeNet.SerialTag V] (G : Network E V) (j₀ : V) (key : E)
    (p q : ℕ)

theorem supplyL :
    2*(Fintype.card E + p + 1) + p ≤
      (Finset.univ.filter (left (net G p q) (.inl j₀) (.inl key))).card := by
  have h := supply (GuardSlots.stageL (E:=E ⊕ Fin p) (V:=V ⊕ Fin q))
    (extraL p q) stageL_inj (by intro i j; simp [extraL]) (by intros; simp [GuardSlots.stageL,extraL])
    _ (left_stage (net G p q) (.inl j₀) (.inl key)) (extra_left G j₀ key p q)
  simpa only [Fintype.card_prod,Fintype.card_option,Fintype.card_sum,Fintype.card_fin,
    Fintype.card_bool,mul_comm] using h

theorem supplyR :
    2*(Fintype.card V + q + 1) + q ≤
      (Finset.univ.filter (right (net G p q) (.inl j₀) (.inl key))).card := by
  have h := supply (GuardSlots.stageR (E:=E ⊕ Fin p) (V:=V ⊕ Fin q))
    (extraR p q) stageR_inj (by intro i j; simp [extraR]) (by intros; simp [GuardSlots.stageR,extraR])
    _ (right_stage (net G p q) (.inl j₀) (.inl key)) (extra_right G j₀ key p q)
  simpa only [Fintype.card_prod,Fintype.card_option,Fintype.card_sum,Fintype.card_fin,
    Fintype.card_bool,mul_comm] using h
end
#print axioms supplyL
#print axioms supplyR
end FreeNet.Distributed.Twelve
