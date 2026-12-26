import Mathlib.Data.Nat.Pairing
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.EquivFin
import SourceRows

noncomputable section
namespace FreeNet

class SerialTag (A : Type) where
  tag : A → ℕ
  inj : Function.Injective tag

namespace SerialTag
variable {A B : Type}
open scoped Classical
set_option maxHeartbeats 300000

instance (n : ℕ) : SerialTag (Fin n) := ⟨Fin.val,Fin.val_injective⟩

instance : SerialTag Bool where
  tag := Bool.toNat
  inj := by rintro (_|_) (_|_) h <;> simp_all

def port : Source.Port → ℕ
  | .x => 0 | .z => 1 | .u => 2 | .w => 3 | .c => 4 | .anchor => 5

def test : Source.Test → ℕ
  | .fixed => 0 | .outer => 1 | .inner => 2 | .banXZ => 3 | .banWC => 4
  | .bindX => 5 | .bindZ => 6 | .bindWA => 7 | .bindWB => 8 | .bindC => 9

instance : SerialTag Source.Port := ⟨port,by intro i j h; cases i <;> cases j <;> simp_all [port]⟩
instance : SerialTag Source.Test := ⟨test,by intro i j h; cases i <;> cases j <;> simp_all [test]⟩

instance [SerialTag A] (p : A → Prop) : SerialTag (Subtype p) where
  tag a := tag a.val
  inj := fun _ _ h => Subtype.ext (inj h)

instance [SerialTag A] [SerialTag B] : SerialTag (A × B) where
  tag p := Nat.pair (tag p.1) (tag p.2)
  inj := by
    intro a b h
    obtain ⟨e,d⟩ := Nat.pair_eq_pair.mp h
    exact Prod.ext (inj e) (inj d)

instance [SerialTag A] {C : A → Type} [∀ a, SerialTag (C a)] : SerialTag (Sigma C) where
  tag p := Nat.pair (tag p.1) (tag p.2)
  inj := by
    rintro ⟨a,b⟩ ⟨i,j⟩ h
    obtain ⟨e,d⟩ := Nat.pair_eq_pair.mp h
    have t : a = i := inj e
    subst i
    exact congrArg (Sigma.mk a) (inj d)

instance [SerialTag A] [SerialTag B] : SerialTag (A ⊕ B) where
  tag := Sum.elim (fun a => 2*tag a) (fun b => 2*tag b+1)
  inj := by
    rintro (a|b) (i|j) h
    · change 2*tag a = 2*tag i at h
      exact congrArg Sum.inl (inj (by omega : tag a = tag i))
    · change 2*tag a = 2*tag j+1 at h
      omega
    · change 2*tag b+1 = 2*tag i at h
      omega
    · change 2*tag b+1 = 2*tag j+1 at h
      exact congrArg Sum.inr (inj (by omega : tag b = tag j))

variable [Fintype A] [SerialTag A]

def lower (a : A) : Finset A := Finset.univ.filter (fun b => tag b < tag a)

theorem lower_lt {a b : A} (h : tag a < tag b) : (lower a).card < (lower b).card := by
  apply Finset.card_lt_card
  refine ⟨fun x hx => Finset.mem_filter.mpr
    ⟨Finset.mem_univ x,((Finset.mem_filter.mp hx).2.trans h)⟩,?_⟩
  intro bad
  exact lt_irrefl _ (Finset.mem_filter.mp (bad
    (show a ∈ lower b from Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩))).2

def rank (a : A) : Fin (Fintype.card A) := ⟨(lower a).card,by
  rw [← Finset.card_univ]
  apply Finset.card_lt_card
  exact ⟨Finset.subset_univ _,fun h =>
    lt_irrefl _ (Finset.mem_filter.mp (h (Finset.mem_univ a))).2⟩⟩

theorem rank_inj : Function.Injective (rank (A:=A)) := by
  intro a b eq
  have e : (lower a).card = (lower b).card := congrArg Fin.val eq
  rcases lt_trichotomy (tag a) (tag b) with h|h|h
  · exact ((lower_lt h).ne e).elim
  · exact inj h
  · exact ((lower_lt h).ne e.symm).elim

variable [Fintype B] [SerialTag B]

def blockRank : (A ⊕ B) → Fin (Fintype.card (A ⊕ B))
  | .inl a => ⟨(rank a).val,by rw [Fintype.card_sum]; have := (rank a).isLt; omega⟩
  | .inr b => ⟨Fintype.card A + (rank b).val,by
      rw [Fintype.card_sum]; have := (rank b).isLt; omega⟩

theorem precedes (a : A) (b : B) :
    (blockRank (Sum.inl (β:=B) a)).val < (blockRank (Sum.inr (α:=A) b)).val :=
  (rank a).isLt.trans_le (Nat.le_add_right _ _)

theorem blockRank_inj : Function.Injective (blockRank (A:=A) (B:=B)) := by
  rintro (a|b) (c|d) h
  · have e := congrArg Fin.val h
    exact congrArg Sum.inl (rank_inj (Fin.ext e))
  · exact ((precedes a d).ne (congrArg Fin.val h)).elim
  · exact ((precedes c b).ne (congrArg Fin.val h.symm)).elim
  · exact congrArg Sum.inr (rank_inj (Fin.ext (Nat.add_left_cancel
      (show Fintype.card A + (rank b).val = Fintype.card A + (rank d).val from
        congrArg Fin.val h))))

#print axioms rank_inj
#print axioms blockRank_inj
end SerialTag
end FreeNet
