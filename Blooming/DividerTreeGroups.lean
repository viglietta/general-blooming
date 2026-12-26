import DividerTreeSides
import GuardSlots

namespace FreeNet.Distributed.DividerTree
noncomputable section
open scoped Classical

variable {q r : ℕ} {A B H : Type} [Fintype A] [Fintype B] [Fintype H]

theorem load_elim (f : A → Support q) (g : B → Support q) (p : Support q) :
    load (Sum.elim f g) p = load f p + load g p := by
  simp only [load,Fintype.card_subtype,Finset.card_filter,Fintype.sum_sum_type,
    Sum.elim_inl,Sum.elim_inr]
  rfl

theorem load_equiv (e : A ≃ B) (f : A → Support q) (p : Support q) :
    load (f ∘ e.symm) p = load f p :=
  Fintype.card_congr (Equiv.subtypeEquiv e.symm (fun _ => Iff.rfl))

abbrev Seed (q : ℕ) (H : Type) := H ⊕ (Fin q × Bool)

variable (e : Seed q H ↪ B)
abbrev Spare := {b // b ∉ Set.range e}

def arrange : Seed q H ⊕ Spare e ≃ B :=
  (Equiv.sumCongr (Equiv.ofInjective e e.injective) (Equiv.refl _)).trans
    (Equiv.sumCompl (fun b => b ∈ Set.range e))

omit [Fintype B] in
theorem arrange_seed (i : Seed q H) : arrange e (.inl i) = e i := rfl

theorem slots (cap : Fintype.card B ≤ Fintype.card H + 2*q + q*r) :
    Nonempty (Spare e ↪ Fin q × Fin r) := by
  have h := Fintype.card_congr (arrange e)
  simp only [Seed,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool] at h
  apply Function.Embedding.nonempty_of_card_le
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]
  omega

variable (side : Bool) (t : Spare e ↪ Fin q × Fin r)

def anchors (side : Bool) : Seed q H → Support q :=
  Sum.elim (fun _ => none) (fun p => some (side,p.1))

def home : B → Support q :=
  (Sum.elim (anchors side) (fun x => some (side,(t x).1))) ∘ (arrange e).symm

omit [Fintype B] in
theorem home_seed (x : Seed q H) : home e side t (e x) = anchors side x := by
  unfold home
  rw [← arrange_seed e x]
  simp only [Function.comp_apply,Equiv.symm_apply_apply,Sum.elim_inl]

omit [Fintype B] in
theorem home_side (b : B) : home e side t b = none ∨ ∃ i, home e side t b = some (side,i) := by
  obtain ⟨(h|p)|x,rfl⟩ := (arrange e).surjective b
  · exact .inl (home_seed e side t (.inl h))
  · exact .inr ⟨p.1,home_seed e side t (.inr p)⟩
  · exact .inr ⟨(t x).1,by simp [home]⟩

theorem home_load (p : Support q) :
    load (home e side t) p = load (fun _ : H => none) p +
      load (fun x : Fin q × Bool => some (side,x.1)) p +
      load (fun x => some (side,(t x).1)) p := by
  unfold home anchors
  rw [load_equiv,load_elim,load_elim]

theorem hub_load : load (home e side t) none = Fintype.card H := by
  rw [home_load]
  simp [load,Fintype.card_subtype]

theorem other_load {s : Bool} (hne : side ≠ s) (i : Fin q) :
    load (home e side t) (some (s,i)) = 0 := by
  rw [home_load]
  simp [load,hne]

theorem group_load (i : Fin q) :
    2 ≤ load (home e side t) (some (side,i)) ∧
    load (home e side t) (some (side,i)) ≤ 2+r := by
  have mid : load (fun x => some (side,(t x).1)) (some (side,i)) ≤ r := by
    let M := {x // some (side,(t x).1) = some (side,i)}
    let f : M → Fin r := fun x => (t x.val).2
    have inj : Function.Injective f := by
      intro x y eq
      have hx : (t x.val).1 = i := (Prod.mk.inj (Option.some.inj x.property)).2
      have hy : (t y.val).1 = i := (Prod.mk.inj (Option.some.inj y.property)).2
      exact Subtype.ext (t.injective (Prod.ext (hx.trans hy.symm) eq))
    exact (Fintype.card_le_of_injective f inj).trans (Fintype.card_fin _).le
  have ends : load (fun x : Fin q × Bool => some (side,x.1)) (some (side,i)) = 2 := by
    let u : {x : Fin q × Bool // some (side,x.1) = some (side,i)} ≃ Bool :=
      { toFun := fun x => x.val.2
        invFun := fun c => ⟨(i,c),rfl⟩
        left_inv := by
          rintro ⟨⟨j,c⟩,h⟩
          have : j = i := (Prod.mk.inj (Option.some.inj h)).2
          subst j
          rfl
        right_inv := fun _ => rfl }
    exact (Fintype.card_congr u).trans Fintype.card_bool
  have hubs : load (fun _ : H => none) (some (side,i)) = 0 := by
    simp [load]
  rw [home_load,ends,hubs]
  omega

section Plan

variable {E V : Type} [Fintype E] [Fintype V] [FreeNet.SerialTag E] [FreeNet.SerialTag V] {G : Network E V} {j₀ : V} {key : E}
    (P : GuardSlots.Plan G j₀ key q)

abbrev Blades (E V : Type) [Fintype E] [Fintype V] := L (X E V) ⊕ R (Y E V)

def leftSeed (l : L (X E V)) (hl : l ∉ Set.range P.left) :
    Seed q Unit ↪ L (X E V) where
  toFun := Sum.elim (fun _ => l) P.left
  inj' := by
    rintro (u|x) (v|y) h
    · exact congrArg Sum.inl (Subsingleton.elim u v)
    · exact (hl ⟨y,h.symm⟩).elim
    · exact (hl ⟨x,h⟩).elim
    · exact congrArg Sum.inr (P.left.injective h)

def rightSeed : Seed q Bool ↪ R (Y E V) where
  toFun := Sum.elim (fun c => P.right (0,c)) (fun p => P.right (p.1.succ,p.2))
  inj' := by
    rintro (c|⟨i,c⟩) (d|⟨j,d⟩) h <;> simp only [Sum.elim_inl,Sum.elim_inr] at h <;>
      have he := P.right.injective h <;> simp at he ⊢
    all_goals first | exact he | exact Fin.succ_ne_zero _ he.1.symm

structure Assignment (r : ℕ) where
  leftHub : L (X E V)
  fresh : leftHub ∉ Set.range P.left
  leftMid : Spare (leftSeed P leftHub fresh) ↪ Fin q × Fin r
  rightMid : Spare (rightSeed P) ↪ Fin q × Fin r

theorem assign_slots
    (hl : Fintype.card (L (X E V)) ≤ 2*q + 1 + q*r)
    (hr : Fintype.card (R (Y E V)) ≤ 2*q + 2 + q*r) :
    Nonempty (Assignment P r) := by
  have fresh : ∃ l, l ∉ Set.range P.left := by
    by_contra! h
    let f : L (X E V) → Set.range P.left := fun l => ⟨l,h l⟩
    have inj : Function.Injective f := fun _ _ eq => congrArg Subtype.val eq
    have n := Fintype.card_le_of_injective f inj
    rw [Fintype.card_range,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool] at n
    have := P.lcap.1
    omega
  obtain ⟨l,free⟩ := fresh
  obtain ⟨u⟩ := slots (r:=r) (leftSeed P l free) (by rw [Fintype.card_unit]; omega)
  obtain ⟨v⟩ := slots (r:=r) (rightSeed P) (by rw [Fintype.card_bool]; omega)
  exact ⟨⟨l,free,u,v⟩⟩

theorem assign
    (hl : Fintype.card (L (X E V)) ≤ 4*q+1)
    (hr : Fintype.card (R (Y E V)) ≤ 4*q+2) :
    Nonempty (Assignment P 2) :=
  assign_slots P (by omega) (by omega)

theorem assign_five : Nonempty (Assignment P 3) :=
  assign_slots P (by have := P.lcap.2; omega) (by have := P.rcap.2; omega)

namespace Assignment
variable {P} (D : Assignment P r)

def mount : Blades E V → Support q :=
  Sum.elim (home _ false D.leftMid) (home _ true D.rightMid)

theorem hub_load : load D.mount none = 3 := by
  unfold mount
  rw [load_elim,DividerTree.hub_load,DividerTree.hub_load,Fintype.card_unit,Fintype.card_bool]

theorem group_load (p : Bool × Fin q) :
    2 ≤ load D.mount (some p) ∧ load D.mount (some p) ≤ 2+r := by
  unfold mount
  rw [load_elim]
  rcases p with ⟨_|_,i⟩
  · rw [other_load _ true _ (by decide : true ≠ false),Nat.add_zero]
    exact DividerTree.group_load _ false _ i
  · rw [other_load _ false _ (by decide : false ≠ true),Nat.zero_add]
    exact DividerTree.group_load _ true _ i

theorem left_hub : D.mount (.inl D.leftHub) = none :=
  home_seed _ false D.leftMid (.inl ())

theorem right_hub (c : Bool) : D.mount (.inr (P.right (0,c))) = none :=
  home_seed _ true D.rightMid (.inl c)

theorem left_end (i : Fin q) (c : Bool) :
    D.mount (.inl (P.left (i,c))) = some (false,i) :=
  home_seed _ false D.leftMid (.inr (i,c))

theorem right_end (i : Fin q) (c : Bool) :
    D.mount (.inr (P.right (i.succ,c))) = some (true,i) :=
  home_seed _ true D.rightMid (.inr (i,c))

theorem left_chain (l : L (X E V)) :
    D.mount (.inl l) = none ∨ ∃ i, D.mount (.inl l) = some (false,i) :=
  home_side _ false D.leftMid l

theorem right_chain (k : R (Y E V)) :
    D.mount (.inr k) = none ∨ ∃ i, D.mount (.inr k) = some (true,i) :=
  home_side _ true D.rightMid k

end Assignment

#print axioms assign
#print axioms assign_five
#print axioms Assignment.hub_load
#print axioms Assignment.group_load
end Plan
end
end FreeNet.Distributed.DividerTree
