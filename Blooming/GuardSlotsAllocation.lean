import GuardSlotsCandidates

noncomputable section
namespace FreeNet.Distributed.GuardSlots
open scoped Classical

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

variable {E V : Type} [Fintype E] [Fintype V] [FreeNet.SerialTag E] [FreeNet.SerialTag V]
    (G : Network E V) (j₀ : V) (key : E)

def nearIndex {q : ℕ} (hq : 0 < q) (i : Fin (q+1)) : Fin q :=
  ⟨min i.val (q-1),by omega⟩

def prevIndex {q : ℕ} (hq : 0 < q) (i : Fin (q+1)) : Fin q :=
  ⟨i.val - 1,by omega⟩

@[simp] theorem near_cast {q : ℕ} (hq : 0 < q) (i : Fin q) :
    nearIndex hq i.castSucc = i :=
  Fin.ext (by change min i.val (q-1) = i.val; omega)

@[simp] theorem prev_succ {q : ℕ} (hq : 0 < q) (i : Fin q) :
    prevIndex hq i.succ = i :=
  Fin.ext (by simp [prevIndex])

structure Plan (q : ℕ) where
  positive : 0 < q
  left : Fin q × Bool ↪ L (X E V)
  right : Fin (q+1) × Bool ↪ R (Y E V)
  lcap : 2*q+1 ≤ Fintype.card (L (X E V)) ∧ Fintype.card (L (X E V)) ≤ 5*q+1
  rcap : 2*q+2 ≤ Fintype.card (R (Y E V)) ∧ Fintype.card (R (Y E V)) ≤ 5*q+2
  leftCost : ∀ p, (used G j₀ key (left p)).card ≤ 4
  rightCost : ∀ p, (rightUsed G j₀ key (right p)).card ≤ 4
  incoming : ∀ i c, rect G j₀ key (left (i,c)) (right (i.castSucc,c)) = none
  outgoing : ∀ i c, rect G j₀ key (left (i,c)) (right (i.succ,c)) = none

theorem of_capacity {q : ℕ} (hq : 0 < q)
    (lcap : 2*q+1 ≤ Fintype.card (L (X E V)) ∧ Fintype.card (L (X E V)) ≤ 5*q+1)
    (rcap : 2*q+2 ≤ Fintype.card (R (Y E V)) ∧ Fintype.card (R (Y E V)) ≤ 5*q+2)
    (pl : 2*q ≤ (poolL G j₀ key).card)
    (pr : 2*(q+1)+8 ≤ (poolR G j₀ key).card) :
    Nonempty (Plan G j₀ key q) := by
  have le : Fintype.card (Fin q × Bool) ≤ Fintype.card ↥(poolL G j₀ key) := by
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,Fintype.card_coe]
    omega
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le le
  let f := e.trans (Function.Embedding.subtype _)
  have hf (p) : (used G j₀ key (f p)).card ≤ 4 :=
    (Finset.mem_filter.mp (e p).property).2
  let ban := fun x : Fin (q+1) × Bool =>
    used G j₀ key (f (nearIndex hq x.1,x.2)) ∪ used G j₀ key (f (prevIndex hq x.1,x.2))
  have bound : ∀ x, (ban x).card ≤ 8 := fun _ =>
    (Finset.card_union_le _ _).trans (Nat.add_le_add (hf _) (hf _))
  have room : Fintype.card (Fin (q+1) × Bool) + 8 ≤ (poolR G j₀ key).card := by
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]
    omega
  have : Nonempty (R (Y E V)) := ⟨.g⟩
  obtain ⟨g,hg⟩ := reserve (poolR G j₀ key) ban bound room
  refine ⟨⟨hq,f,g,lcap,rcap,hf,fun x => (Finset.mem_filter.mp (hg x).1).2,?_,?_⟩⟩
  · intro i c
    have h := (hg (i.castSucc,c)).2
    simp [ban,used] at h
    exact h.1
  · intro i c
    have h := (hg (i.succ,c)).2
    simp [ban,used] at h
    exact h.2

omit [FreeNet.SerialTag E] [FreeNet.SerialTag V] in
theorem counts {b : ℕ} (he : Fintype.card E = b) (hv : Fintype.card V = b + 20) :
    Fintype.card (L (X E V)) = 5*b + 47 ∧ Fintype.card (R (Y E V)) = 5*b + 65 := by
  rw [RelayTransfer.left_count,RelayTransfer.right_count]
  simp [X,Y,Index,last,he,hv]
  omega

theorem allocate {b : ℕ} (hb : 27 ≤ b)
    (he : Fintype.card E = b) (hv : Fintype.card V = b + 20)
    (hd : ∀ i, Nat.card {j // ((G.gate j).band i).isSome} ≤ 2) :
    Nonempty (Plan G j₀ key (b+14)) := by
  obtain ⟨l,r⟩ := counts he hv
  have pl := poolL_count G j₀ key hd
  have pr := poolR_count G j₀ key
  apply of_capacity <;> omega

#print axioms counts
#print axioms allocate
end FreeNet.Distributed.GuardSlots
