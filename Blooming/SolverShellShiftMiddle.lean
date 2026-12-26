import SolverShellShiftTags
import DividerTreeOrder

noncomputable section
namespace FreeNet.SerialTag
open Distributed.DividerTree
open scoped Classical
set_option maxHeartbeats 350000

variable {A : Type} [SerialTag A]

def leftTag : L A → ℕ
  | .x i => 5 + tag i
  | .s => 0 | .t => 1 | .u => 2 | .v => 3 | .w => 4

def rightTag : R A → ℕ
  | .b i => 3 + tag i
  | .g => 0 | .p => 1 | .q => 2

instance : SerialTag (L A) where
  tag := leftTag
  inj := by
    intro i j h
    cases i <;> cases j <;> simp only [leftTag] at h <;> try rfl
    · exact congrArg L.x (inj (Nat.add_left_cancel h))
    all_goals omega

instance : SerialTag (R A) where
  tag := rightTag
  inj := by
    intro i j h
    cases i <;> cases j <;> simp only [rightTag] at h <;> try rfl
    · exact congrArg R.b (inj (Nat.add_left_cancel h))
    all_goals omega

variable {q : ℕ} {H : Type} [Fintype A] [Fintype H] (e : Seed q H ↪ A)

omit [SerialTag A] in
theorem spare_room (cap : Fintype.card A ≤ Fintype.card H + 4*q) :
    Fintype.card (Spare e) ≤ 2*q := by
  have h := Fintype.card_congr (arrange e)
  simp only [Seed,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool] at h
  omega

def middle (cap : Fintype.card A ≤ Fintype.card H + 4*q) :
    Spare e ↪ Fin q × Fin 2 where
  toFun x := (⟨(rank x).val / 2,by
    have h := (rank x).isLt.trans_le (spare_room e cap)
    omega⟩,⟨(rank x).val % 2,by omega⟩)
  inj' := by
    intro x y h
    have u : (rank x).val / 2 = (rank y).val / 2 := congrArg (fun z => z.1.val) h
    have v : (rank x).val % 2 = (rank y).val % 2 := congrArg (fun z => z.2.val) h
    exact rank_inj (Fin.ext (by omega))

variable (cap : Fintype.card A ≤ Fintype.card H + 4*q) (x : Spare e)

theorem phase_spare (side : Bool) :
    Distributed.DividerTree.phase (home e side (middle e cap) x.val) = 2*((rank x).val / 2)+1+side.toNat := by
  change Distributed.DividerTree.phase (home e side (middle e cap) (arrange e (.inr x))) = _
  rw [home,Function.comp_apply,Equiv.symm_apply_apply]
  rfl

theorem position_spare (hubOrder : H → Bool) :
    Distributed.DividerTree.rank e (middle e cap) hubOrder x.val = (rank x).val % 2 + 1 := by
  change Distributed.DividerTree.rank e (middle e cap) hubOrder (arrange e (.inr x)) = _
  rw [Distributed.DividerTree.rank,Equiv.symm_apply_apply]
  rfl

#print axioms middle
#print axioms phase_spare
end FreeNet.SerialTag
