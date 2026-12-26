import DividerSupply

noncomputable section
namespace FreeNet.Distributed.Twelve
open scoped Classical
open GuardSlots

private theorem reserve {A B : Type} [Fintype A] [Fintype B] [Nonempty B]
    (pool : Finset B) (bad : A → Finset B) (h : ∀ a, (bad a).card ≤ 8)
    (room : Fintype.card A + 8 ≤ pool.card) :
    ∃ f : A ↪ B, ∀ a, f a ∈ pool ∧ f a ∉ bad a := by
  have part (s : Finset A) : ∃ f : A → B, Set.InjOn f s ∧ ∀ a ∈ s, f a ∈ pool ∧ f a ∉ bad a := by
    induction s using Finset.induction_on with
    | empty =>
      obtain ⟨b⟩ := ‹Nonempty B›
      exact ⟨fun _ => b,by simp,by simp⟩
    | @insert i s hi ih =>
      obtain ⟨f,hf,free⟩ := ih
      have hs := Finset.card_le_univ (insert i s)
      rw [Finset.card_insert_of_notMem hi] at hs
      have lt : (s.image f ∪ bad i).card < pool.card := by
        have := Finset.card_union_le (s.image f) (bad i)
        have := Finset.card_image_le (s:=s) (f:=f)
        have := h i
        omega
      obtain ⟨b,hb⟩ := Finset.exists_mem_notMem_of_card_lt_card lt
      have ok := hb.2
      simp only [Finset.mem_union,Finset.mem_image,not_or] at ok
      let g := fun a => if a = i then b else f a
      have out (a) (ha : a ∈ s) : g a = f a := by
        have hne : a ≠ i := fun e => hi (e ▸ ha)
        simp [g,hne]
      refine ⟨g,?_,?_⟩
      · intro x hx y hy e
        rcases Finset.mem_insert.mp hx with rfl|hxs <;>
          rcases Finset.mem_insert.mp hy with rfl|hys
        · rfl
        · rw [out y hys] at e
          exact (ok.1 ⟨y,hys,by simpa [g] using e.symm⟩).elim
        · rw [out x hxs] at e
          exact (ok.1 ⟨x,hxs,by simpa [g] using e⟩).elim
        · rw [out x hxs,out y hys] at e
          exact hf hxs hys e
      · intro a ha
        rcases Finset.mem_insert.mp ha with rfl|h'
        · simpa [g] using And.intro hb.1 ok.2
        rw [out a h']
        exact free a h'
  obtain ⟨f,hf,free⟩ := part Finset.univ
  exact ⟨⟨f,fun _ _ h => hf (Finset.mem_univ _) (Finset.mem_univ _) h⟩,
    fun a => free a (Finset.mem_univ _)⟩

variable {E V : Type} [Fintype E] [Fintype V] [FreeNet.SerialTag E] [FreeNet.SerialTag V] {G : Network E V} {j₀ : V} {key : E} {q : ℕ}

def Ends (P : Plan G j₀ key q) : Prop :=
  (∀ a, left G j₀ key (P.left a)) ∧ ∀ b, right G j₀ key (P.right b)

theorem of_capacity {q : ℕ} (hq : 0 < q)
    (lcap : 2*q+1 ≤ Fintype.card (L (X E V)) ∧ Fintype.card (L (X E V)) ≤ 5*q+1)
    (rcap : 2*q+2 ≤ Fintype.card (R (Y E V)) ∧ Fintype.card (R (Y E V)) ≤ 5*q+2)
    (pl : 2*q ≤ (Finset.univ.filter (left G j₀ key)).card)
    (pr : 2*(q+1)+8 ≤ (Finset.univ.filter (right G j₀ key)).card) :
    ∃ P : Plan G j₀ key q, Ends P := by
  have le : Fintype.card (Fin q × Bool) ≤ Fintype.card ↥(Finset.univ.filter (left G j₀ key)) := by
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,Fintype.card_coe]
    omega
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le le
  let f := e.trans (Function.Embedding.subtype _)
  have hf (p) : (used G j₀ key (f p)).card ≤ 4 :=
    cheap.four (Finset.mem_filter.mp (e p).property).2
  let ban := fun x : Fin (q+1) × Bool =>
    used G j₀ key (f (nearIndex hq x.1,x.2)) ∪ used G j₀ key (f (prevIndex hq x.1,x.2))
  have bound : ∀ x, (ban x).card ≤ 8 := fun _ =>
    (Finset.card_union_le _ _).trans (Nat.add_le_add (hf _) (hf _))
  have room : Fintype.card (Fin (q+1) × Bool) + 8 ≤ (Finset.univ.filter (right G j₀ key)).card := by
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]
    omega
  have : Nonempty (R (Y E V)) := ⟨.g⟩
  obtain ⟨g,hg⟩ := reserve (Finset.univ.filter (right G j₀ key)) ban bound room
  refine ⟨⟨hq,f,g,lcap,rcap,hf,fun x => cheap.four (Finset.mem_filter.mp (hg x).1).2,?_,?_⟩,
    fun p => (Finset.mem_filter.mp (e p).property).2,fun x => (Finset.mem_filter.mp (hg x).1).2⟩
  · intro i c
    have h := (hg (i.castSucc,c)).2
    simp [ban,used] at h
    exact h.1
  · intro i c
    have h := (hg (i.succ,c)).2
    simp [ban,used] at h
    exact h.2

def Fits {A : Type} (S : Finset A) (sing : A → Prop) : Prop :=
  2 + 2*S.card ≤ 12 ∨ (∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ sing a ∧ sing b ∧ 2+2*S.card-2 ≤ 12)

private theorem fits {A : Type} {S T : Finset A} {p : A → Prop} (h : cheap S p)
    (extra : T.card ≤ S.card+2) (sub : ∀ x, p x → x ∈ T) : Fits T p := by
  rcases h with bound|⟨bound,a,b,ne,ha,hb⟩
  · exact .inl (by omega)
  · exact .inr ⟨a,sub _ ha,b,sub _ hb,ne,ha,hb,by omega⟩

theorem fits_left (P : Plan G j₀ key q) (e : Ends P)
    (hd : ∀ i, Nat.card {j // ((G.gate j).band i).isSome} ≤ 2) (l : L (X E V)) :
    Fits (P.totalL l) (fun k => singleL (rect G j₀ key l k)) := by
  by_cases h : ∃ a, P.left a = l
  · obtain ⟨a,rfl⟩ := h
    apply fits (e.1 a)
    · exact (Finset.card_union_le _ _).trans (Nat.add_le_add le_rfl (P.guardsL a))
    · rintro k ⟨A,B,eq,_⟩
      exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,by rw [eq];rfl⟩)
  have none : Finset.univ.filter (P.guard l) = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro k hk
    obtain ⟨i,c,t,_⟩ := (Finset.mem_filter.mp hk).2
    exact h ⟨_,t⟩
  rw [Plan.totalL,none,Finset.union_empty]
  exact .inl (by have := used_card G j₀ key hd l; omega)

theorem fits_right (P : Plan G j₀ key q) (e : Ends P)
    (hu : ∃ i, G.gate j₀ = .unary i) (k : R (Y E V)) :
    Fits (P.totalR k) (fun l => singleR (rect G j₀ key l k)) := by
  by_cases h : ∃ a, P.right a = k
  · obtain ⟨a,rfl⟩ := h
    apply fits (e.2 a)
    · exact (Finset.card_union_le _ _).trans (Nat.add_le_add le_rfl (P.guardsR a))
    · rintro l ⟨A,B,eq,_⟩
      exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,by rw [eq];rfl⟩)
  have none : Finset.univ.filter (fun l => P.guard l k) = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro l hl
    obtain ⟨i,c,_,t|t⟩ := (Finset.mem_filter.mp hl).2
    · exact h ⟨_,t⟩
    · exact h ⟨_,t⟩
  rw [Plan.totalR,none,Finset.union_empty]
  exact .inl (by have := rightUsed_card G j₀ key hu k; omega)

#print axioms of_capacity
#print axioms fits_left
#print axioms fits_right
end FreeNet.Distributed.Twelve
