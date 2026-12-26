import DistributedBound
import CompactTransferCost

noncomputable section
namespace FreeNet.Distributed
open scoped Classical

private theorem greedy {A B : Type} [Fintype A] [Fintype B] [Nonempty B]
    (bad : A → Finset B) (h : ∀ a, (bad a).card ≤ 10)
    (room : Fintype.card A + 10 ≤ Fintype.card B) :
    ∃ f : A ↪ B, ∀ a, f a ∉ bad a := by
  have part (s : Finset A) : ∃ f : A → B, Set.InjOn f s ∧ ∀ a ∈ s, f a ∉ bad a := by
    induction s using Finset.induction_on with
    | empty =>
      obtain ⟨b⟩ := ‹Nonempty B›
      exact ⟨fun _ => b,by simp,by simp⟩
    | @insert i s hi ih =>
      obtain ⟨f,hf,free⟩ := ih
      have hs := Finset.card_le_univ (insert i s)
      rw [Finset.card_insert_of_notMem hi] at hs
      have lt : (s.image f ∪ bad i).card < Fintype.card B := by
        have := Finset.card_union_le (s.image f) (bad i)
        have := Finset.card_image_le (s:=s) (f:=f)
        have := h i
        omega
      obtain ⟨b,hb⟩ := Finset.exists_mem_notMem_of_card_lt_card
        (show (s.image f ∪ bad i).card < (Finset.univ : Finset B).card by simpa)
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
        · simpa [g] using ok.2
        rw [out a h']
        exact free a h'
  obtain ⟨f,hf,free⟩ := part Finset.univ
  exact ⟨⟨f,fun _ _ h => hf (Finset.mem_univ _) (Finset.mem_univ _) h⟩,
    fun a => free a (Finset.mem_univ _)⟩

variable {E V : Type} [Fintype E] [Fintype V] [FreeNet.SerialTag E] [FreeNet.SerialTag V] (G : Network E V) (j₀ : V) (z₀ : E)

def used (l : L (X E V)) : Finset (R (Y E V)) :=
  Finset.univ.filter fun k => (rect G j₀ z₀ l k).isSome

theorem used_card (hd : ∀ i, Nat.card {j // ((G.gate j).band i).isSome} ≤ 2)
    (l : L (X E V)) : (used G j₀ z₀ l).card ≤ 5 := by
  simpa only [Across,Nat.card_eq_fintype_card,Fintype.card_subtype,used] using
    across_bound G j₀ z₀ hd l

structure Allocation (q : ℕ) where
  left : Fin q × Bool ↪ L (X E V)
  right : Fin (q+1) × Bool ↪ R (Y E V)
  lcap : 2*q+1 ≤ Fintype.card (L (X E V)) ∧ Fintype.card (L (X E V)) ≤ 4*q+1
  rcap : 2*q+2 ≤ Fintype.card (R (Y E V)) ∧ Fintype.card (R (Y E V)) ≤ 4*q+2
  incoming : ∀ i b, rect G j₀ z₀ (left (i,b)) (right (i.castSucc,b)) = none
  outgoing : ∀ i b, rect G j₀ z₀ (left (i,b)) (right (i.succ,b)) = none

theorem allocate (hd : ∀ i, Nat.card {j // ((G.gate j).band i).isSome} ≤ 2)
    (big : 24 ≤ Fintype.card E + Fintype.card V) :
    ∃ q, Nonempty (Allocation G j₀ z₀ q) := by
  let m := Fintype.card E + Fintype.card V
  let q := (3*m+9)/4
  have l : Fintype.card (L (X E V)) = 2*m + Fintype.card E + 7 := by
    rw [RelayTransfer.left_count]
    simp [X,Index,last,m]
    ring
  have r : Fintype.card (R (Y E V)) = 2*m + Fintype.card V + 5 := by
    rw [RelayTransfer.right_count]
    simp [Y,Index,last,m]
    ring
  have q0 : 0 < q := by unfold q; omega
  have le : Fintype.card (Fin q × Bool) ≤ Fintype.card (L (X E V)) := by
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]
    unfold q m at *
    omega
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le le
  let A (i : Fin (q+1)) : Fin q := ⟨min i.val (q-1),by omega⟩
  let B (i : Fin (q+1)) : Fin q := ⟨i.val-1,by omega⟩
  let ban := fun x : Fin (q+1) × Bool =>
    used G j₀ z₀ (f (A x.1,x.2)) ∪ used G j₀ z₀ (f (B x.1,x.2))
  have bound : ∀ x, (ban x).card ≤ 10 := fun _ =>
    (Finset.card_union_le _ _).trans (Nat.add_le_add (used_card G j₀ z₀ hd _)
      (used_card G j₀ z₀ hd _))
  have space : Fintype.card (Fin (q+1) × Bool) + 10 ≤ Fintype.card (R (Y E V)) := by
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]
    unfold q m at *
    omega
  have : Nonempty (R (Y E V)) := ⟨.g⟩
  obtain ⟨g,hg⟩ := greedy ban bound space
  refine ⟨q,⟨⟨f,g,?_,?_,?_,?_⟩⟩⟩
  · rw [l]; unfold q m; omega
  · rw [r]; unfold q m; omega
  · intro i b
    have h := hg (i.castSucc,b)
    have e : A i.castSucc = i := Fin.ext (by change min i.val (q-1) = i.val; omega)
    simp [ban,used,e] at h
    exact h.1
  · intro i b
    have h := hg (i.succ,b)
    have e : B i.succ = i := Fin.ext (by simp [B])
    simp [ban,used,e] at h
    exact h.2

#print axioms allocate
end FreeNet.Distributed
