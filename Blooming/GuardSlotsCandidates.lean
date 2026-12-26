import DistributedSlots

noncomputable section
namespace FreeNet.Distributed.GuardSlots
open scoped Classical

variable {E V : Type} [Fintype E] [Fintype V] [FreeNet.SerialTag E] [FreeNet.SerialTag V]
    (G : Network E V) (j₀ : V) (key : E)

def rightUsed (k : R (Y E V)) : Finset (L (X E V)) :=
  Finset.univ.filter fun l => (rect G j₀ key l k).isSome

theorem rightUsed_card (hu : ∃ i, G.gate j₀ = .unary i) (k : R (Y E V)) :
    (rightUsed G j₀ key k).card ≤ 5 := by
  simpa only [Along,Nat.card_eq_fintype_card,Fintype.card_subtype,rightUsed] using
    along_bound G j₀ key hu k

def poolL : Finset (L (X E V)) :=
  Finset.univ.filter fun l => (used G j₀ key l).card ≤ 4

def poolR : Finset (R (Y E V)) :=
  Finset.univ.filter fun k => (rightUsed G j₀ key k).card ≤ 4

private theorem pair_card {A : Type} (x y : A) : ({x,y} : Finset A).card ≤ 2 := by
  have h := Finset.card_insert_le x ({y} : Finset A)
  simpa using h

private theorem four_card {A : Type} (a b c d : A) :
    ({a,b,c,d} : Finset A).card ≤ 4 := by
  have t := Finset.card_insert_le a ({b,c,d} : Finset A)
  have u := Finset.card_insert_le b ({c,d} : Finset A)
  have w := pair_card c d
  omega

theorem ordinary_left (i : E) (ne : i ≠ key)
    (hd : Nat.card {j // ((G.gate j).band i).isSome} ≤ 2) :
    L.x (.inl i) ∈ poolL G j₀ key := by
  let U : Finset V := Finset.univ.filter (fun j => ((G.gate j).band i).isSome)
  have hU : U.card ≤ 2 := by
    simpa only [Nat.card_eq_fintype_card,Fintype.card_subtype,U] using hd
  let T := U.image (fun j => (R.b (.inl j) : R (Y E V)))
  let a : R (Y E V) := .b (.inr (index (.inl i),false))
  let b : R (Y E V) := .b (.inr (index (.inl i),true))
  have sub : used G j₀ key (.x (.inl i)) ⊆ T ∪ {a,b} := by
    intro k hk
    have h := (Finset.mem_filter.mp hk).2
    rcases k with (j|⟨l,c⟩)|_|_|_
    · apply Finset.mem_union_left
      exact Finset.mem_image.mpr ⟨j,by simpa [U,rect] using h,rfl⟩
    · cases c <;> simp [rect] at h <;> simp [a,b,h]
    all_goals simp [rect,ne] at h
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _,(Finset.card_le_card sub).trans ?_⟩
  exact (Finset.card_union_le _ _).trans
    (Nat.add_le_add (Finset.card_image_le.trans hU) (pair_card a b))

def slot : Option (E ⊕ V) → Index E V
  | none => Fin.last _
  | some z => index z

theorem slot_inj : Function.Injective (slot (E := E) (V := V)) := by
  rintro (_|x) (_|y) h
  · rfl
  · have e : last E V = (index y).val := congrArg Fin.val h
    exact ((index_lt y).ne e.symm).elim
  · have e : (index x).val = last E V := congrArg Fin.val h
    exact ((index_lt x).ne e).elim
  exact congrArg some (index_inj h)

def stageL (p : Option E × Bool) : L (X E V) :=
  .x (.inr (slot (p.1.map Sum.inl), p.2))

def stageR (p : Option V × Bool) : R (Y E V) :=
  .b (.inr (slot (p.1.map Sum.inr), p.2))

theorem stageL_inj : Function.Injective (stageL (E := E) (V := V)) := by
  rintro ⟨u,c⟩ ⟨v,d⟩ h
  obtain ⟨e,rfl⟩ := Prod.mk.inj (Sum.inr.inj (L.x.inj h))
  have := slot_inj e
  cases u <;> cases v <;> simp_all

theorem stageR_inj : Function.Injective (stageR (E := E) (V := V)) := by
  rintro ⟨u,c⟩ ⟨v,d⟩ h
  obtain ⟨e,rfl⟩ := Prod.mk.inj (Sum.inr.inj (R.b.inj h))
  have := slot_inj e
  cases u <;> cases v <;> simp_all

theorem stageL_good (z : Option E) (c : Bool) :
    stageL (z,c) ∈ poolL G j₀ key := by
  let k : Index E V := slot (z.map Sum.inl)
  have ne (j : V) : k ≠ index (.inr j) := by
    intro h
    have h' : z.map (Sum.inl (β := V)) = some (.inr j) := slot_inj h
    cases z <;> simp at h'
  let prev : Index E V := ⟨k.val - 1,by omega⟩
  let a : R (Y E V) := if k.val = 0 then .p else .b (.inr (prev,false))
  let b : R (Y E V) := if k.val = 0 then .q else .b (.inr (prev,true))
  let f : R (Y E V) := .b (.inr (k,false))
  let g₁ : R (Y E V) := .b (.inr (k,true))
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _,le_trans (Finset.card_le_card ?_) (four_card a b f g₁)⟩
  intro y h
  have hy : (rect G j₀ key (.x (.inr (k,c))) y).isSome := (Finset.mem_filter.mp h).2
  rcases y with (j|⟨l,d⟩)|_|_|_
  · simp [rect,ne j] at hy
  · by_cases e : k = l
    · subst l; cases d <;> simp [f,g₁]
    have ht : k.val = l.val+1 := by simpa [rect,e] using hy
    have hn : k.val ≠ 0 := by omega
    have he : l = prev := Fin.ext (by change l.val = k.val - 1; omega)
    subst l; cases d <;> (simp only [a,b,ite_eq_right hn]; simp)
  all_goals simp [rect] at hy
  all_goals simp [a,b,hy]

theorem stageR_good (z : Option V) (c : Bool) :
    stageR (z,c) ∈ poolR G j₀ key := by
  let k : Index E V := slot (z.map Sum.inr)
  have ne (i : E) : k ≠ index (.inl i) := by
    intro h
    have h' : z.map (Sum.inr (α := E)) = some (.inl i) := slot_inj h
    cases z <;> simp at h'
  let next : Index E V := ⟨min (k.val+1) (last E V),by omega⟩
  let a : L (X E V) := if k.val = last E V then .v else .x (.inr (next,false))
  let b : L (X E V) := if k.val = last E V then .w else .x (.inr (next,true))
  let f : L (X E V) := .x (.inr (k,false))
  let g₁ : L (X E V) := .x (.inr (k,true))
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _,le_trans (Finset.card_le_card ?_) (four_card a b f g₁)⟩
  intro y h
  have hy : (rect G j₀ key y (.b (.inr (k,c)))).isSome := (Finset.mem_filter.mp h).2
  rcases y with ((i|⟨l,d⟩)|_|_|_|_|_)
  · simp [rect,ne i] at hy
  · by_cases e : l = k
    · subst l; cases d <;> simp [f,g₁]
    have ht : l.val = k.val+1 := by simpa [rect,e] using hy
    have hn : k.val ≠ last E V := by omega
    have he : l = next := Fin.ext (by change l.val = min (k.val + 1) _; omega)
    subst l; cases d <;> (simp only [a,b,ite_eq_right hn]; simp)
  all_goals simp [rect,-Fin.val_eq_zero_iff] at hy
  all_goals simp [a,b,hy]

theorem poolR_count :
    2 * Fintype.card V + 2 ≤ (poolR G j₀ key).card := by
  let s := (Finset.univ : Finset (Option V × Bool)).image (stageR (E := E))
  have sub : s ⊆ poolR G j₀ key := by
    intro k hk
    obtain ⟨⟨z,c⟩,_,rfl⟩ := Finset.mem_image.mp hk
    exact stageR_good _ _ _ _ _
  have e : s.card = 2 * Fintype.card V + 2 := by
    unfold s
    rw [Finset.card_image_of_injective _ stageR_inj]
    simp [Fintype.card_prod,Fintype.card_option]
    ring
  rw [← e]
  exact Finset.card_le_card sub

theorem poolL_count (hd : ∀ i, Nat.card {j // ((G.gate j).band i).isSome} ≤ 2) :
    3 * Fintype.card E + 1 ≤ (poolL G j₀ key).card := by
  let U := Finset.univ.erase key
  let f := fun i => (L.x (.inl i) : L (X E V))
  let a := U.image f
  let b := (Finset.univ : Finset (Option E × Bool)).image (stageL (V := V))
  have sub : a ∪ b ⊆ poolL G j₀ key := by
    intro l hl
    rcases Finset.mem_union.mp hl with h|h
    · obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp h
      exact ordinary_left _ _ _ i (Finset.mem_erase.mp hi).1 (hd i)
    obtain ⟨⟨z,c⟩,_,rfl⟩ := Finset.mem_image.mp h
    exact stageL_good _ _ _ _ _
  have no : Disjoint a b := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨j,_,e⟩ := Finset.mem_image.mp hy
    simp [f,stageL] at e
  have nonempty : Nonempty E := ⟨key⟩
  have pos : 0 < Fintype.card E := Fintype.card_pos
  have ac : a.card = Fintype.card E - 1 := by
    have fi : Function.Injective f := by intro i j e; simpa [f] using e
    rw [show a = U.image f from rfl,Finset.card_image_of_injective _ fi]
    simp [U,Finset.card_erase_of_mem]
  have bc : b.card = 2 * Fintype.card E + 2 := by
    unfold b
    rw [Finset.card_image_of_injective _ stageL_inj]
    simp [Fintype.card_prod,Fintype.card_option]
    ring
  have c := Finset.card_le_card sub
  rw [Finset.card_union_of_disjoint no] at c
  omega

#print axioms poolL_count
#print axioms poolR_count
end FreeNet.Distributed.GuardSlots
