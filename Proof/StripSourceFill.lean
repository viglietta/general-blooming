import StripSourceCount
import SolverShellShiftSchedule

noncomputable section
namespace SaddleMount.Strip.Source.Order
open FreeNet.Distributed FreeNet.Distributed.DividerTree FreeNet.Distributed.Twelve
open scoped Classical

variable {q : ℕ} {B H A : Type} [Fintype B] [Fintype H] [Fintype A]

def fill [FreeNet.SerialTag A] (u : A ↪ Fin q × Fin 2) : A ↪ Fin q × Fin 2 :=
  let e := FreeNet.SerialTag.order A
  have d : Fintype.card A ≤ q*2 := by
    simpa using Fintype.card_le_of_injective u u.injective
  ⟨fun a => (⟨(e a).val/2,by omega⟩,⟨(e a).val%2,by omega⟩),by
    intro a b h
    have p : (e a).val/2=(e b).val/2 := congrArg (fun p : Fin q × Fin 2 => p.1.val) h
    have v : (e a).val%2=(e b).val%2 := congrArg (fun p : Fin q × Fin 2 => p.2.val) h
    exact e.injective (Fin.ext (by omega))⟩

theorem count_lt (n i : ℕ) : (∑ j : Fin n, if j.val < i then 1 else 0) = min n i := by
  have aux : {j : Fin n // j.val < i} ≃ Fin (min n i) :=
    ⟨fun j => ⟨j.val.val,by omega⟩,
      fun j => ⟨⟨j.val,by omega⟩,by dsimp; omega⟩,fun _ => rfl,fun _ => rfl⟩
  rw [←Finset.card_filter,←Fintype.card_subtype]
  exact (Fintype.card_congr aux).trans (Fintype.card_fin _)

theorem fill_count [FreeNet.SerialTag A] (u : A ↪ Fin q × Fin 2) (i : ℕ) :
    (∑ x : A, if (fill u x).1.val < i then 1 else 0) = min (Fintype.card A) (2*i) := by
  apply Eq.trans _ (count_lt _ _)
  refine Fintype.sum_equiv (FreeNet.SerialTag.order A) _ _ (fun x => ?_)
  change (if ((FreeNet.SerialTag.order A) x).val/2 < i then 1 else 0) = _
  split_ifs <;> omega

theorem below (k : B → ℕ) (inj : Function.Injective k) (b : B) :
    place k b = (∑ x : B, if k x < k b then 1 else 0) + 1 := by
  have e : (Finset.univ.filter fun x => k x ≤ k b) =
      insert b (Finset.univ.filter fun x => k x < k b) := by
    ext x
    simp only [Finset.mem_insert,Finset.mem_filter,Finset.mem_univ,true_and]
    constructor
    · intro h
      rcases h.eq_or_lt with q|q
      · exact Or.inl (inj q)
      · exact Or.inr q
    · rintro (rfl|h)
      · exact le_rfl
      · exact h.le
  rw [place,e,Finset.card_insert_of_notMem (by simp),Finset.card_filter]

def key (e : Seed q H ↪ B) (t : Spare e ↪ Fin q × Fin 2) (o : H → Bool) (side : Bool)
    (b : B) := 4*phase (home e side t b) + rank e t o b

theorem key_count [FreeNet.SerialTag B] (e : Seed q H ↪ B) (u : Spare e ↪ Fin q × Fin 2)
    (o : H → Bool) (side : Bool) (i : Fin q) :
    (∑ x : B, if key e (fill u) o side x < 4*(2*i.val+1+side.toNat) then 1 else 0) =
      Fintype.card H + 2*i.val + min (Fintype.card (Spare e)) (2*i.val) := by
  let f := fun x : B => if key e (fill u) o side x < 4*(2*i.val+1+side.toNat) then 1 else 0
  let L := fun p : Fin q × Bool => if p.1.val < i.val then 1 else 0
  let M := fun x : Spare e => if (fill u x).1.val < i.val then 1 else 0
  have eq : ∀ x, f (arrange e x) =
      (Sum.elim (Sum.elim (fun _ : H => 1) L) M) x := by
    rintro ((h|⟨j,b⟩)|x)
    · simp only [f,key,DividerTree.home,rank,Function.comp_apply,Equiv.symm_apply_apply,Sum.elim_inl,
        anchors,phase,extremity]
      split_ifs <;> omega
    · simp only [f,L,key,DividerTree.home,rank,Function.comp_apply,Equiv.symm_apply_apply,Sum.elim_inl,
        Sum.elim_inr,anchors,phase,extremity]
      split_ifs <;> omega
    · simp only [f,M,key,DividerTree.home,rank,Function.comp_apply,Equiv.symm_apply_apply,Sum.elim_inr,phase]
      split_ifs <;> omega
  have t : ∑ x, f x = ∑ x, (Sum.elim (Sum.elim (fun _ : H => 1) L) M) x :=
    (Fintype.sum_equiv (arrange e) _ _ (fun x => (eq x).symm)).symm
  have e₁ : ∑ x, L x = 2*i.val := by
    rw [Fintype.sum_prod_type]
    simp only [L,Fintype.sum_bool]
    rw [Finset.sum_add_distrib,count_lt,min_eq_right i.isLt.le,two_mul]
  change (∑ x, f x) = _
  rw [t,Fintype.sum_sum_type,Fintype.sum_sum_type]
  simp only [Sum.elim_inl,Sum.elim_inr,e₁,M,fill_count,Finset.sum_const,Finset.card_univ,
    smul_eq_mul,mul_one]

#print axioms key_count
end SaddleMount.Strip.Source.Order
end
