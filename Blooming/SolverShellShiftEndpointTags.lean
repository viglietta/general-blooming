import SolverShellShiftFixed

noncomputable section
namespace FreeNet.Distributed.Twelve.ShellScale.Schedule
set_option maxHeartbeats 350000
set_option synthInstance.maxSize 512

def address (base first size i : ℕ) (c : Bool) :=
  if i < size then base + (2*Nat.pair (first+i) c.toNat + 1)
  else base + 2*(2*(2*(i-size)+c.toNat)+1)

private theorem tag_pick {A B : Type} [Fintype A] [SerialTag A] [SerialTag B]
    {k p : ℕ} (room : 2*(k-Fintype.card A) ≤ p)
    (f : (A × Bool) ⊕ Fin p → B) (base first : ℕ)
    (stage : ∀ a c, SerialTag.tag (f (.inl (a,c))) =
      base + (2*Nat.pair (first+(SerialTag.rank a).val) c.toNat + 1))
    (padding : ∀ i, SerialTag.tag (f (.inr i)) = base + 2*(2*i.val+1))
    (i : Fin k) (c : Bool) :
    SerialTag.tag (f (SerialTag.pick (A:=A) room (i,c))) =
      address base first (Fintype.card A) i.val c := by
  by_cases h : i.val < Fintype.card A
  · rw [SerialTag.pick,dite_eq_left h,address,ite_eq_left h,stage]
    have e : SerialTag.rank ((SerialTag.order A).symm ⟨i.val,h⟩) = ⟨i.val,h⟩ :=
      (SerialTag.order A).apply_symm_apply _
    rw [e]
  rw [SerialTag.pick_spare room i (not_lt.mp h),address,ite_eq_right h,padding]

variable {n : ℕ} (I : SingleCut.Instance n)

structure BlockOrder : Prop where
  left : ∀ a : Bits I, (index (Sum.inl (β:=Rows I) a)).val = (SerialTag.rank a).val
  right : ∀ b : Rows I, (index (Sum.inr (α:=Bits I) b)).val =
    Fintype.card (Bits I) + (SerialTag.rank b).val

variable {I}

theorem BlockOrder.sorted (u : BlockOrder I) : Ordered (Bits I) (Rows I) := by
  intro a b
  rw [u.left,u.right]
  exact (SerialTag.rank a).isLt.trans_le (Nat.le_add_right _ _)

theorem BlockOrder.left_tag (u : BlockOrder I) (i : Fin (groups I)) (c : Bool) :
    SerialTag.tag (fromLeft I (i,c)) = address 5 0 (Fintype.card (Bits I)) i.val c := by
  refine tag_pick (A:=Bits I) (roomL I)
    (rowLabel (V:=ForkTransfer.V I) (q:=extraV I)) 5 0 ?_ (fun _ => rfl) i c
  intro a b
  change 5 + (2*Nat.pair (index (Sum.inl (β:=Rows I) a)).val b.toNat + 1) = _
  rw [u.left,zero_add]

theorem BlockOrder.right_tag (u : BlockOrder I) (j : Fin (groups I+1)) (c : Bool) :
    SerialTag.tag (fromRight I (j,c)) =
      address 3 (Fintype.card (Bits I)) (Fintype.card (Rows I)) j.val c := by
  refine tag_pick (A:=Rows I) (roomR I)
    (colLabel (E:=ForkTransfer.E I) (p:=extraE I)) 3 (Fintype.card (Bits I))
    ?_ (fun _ => rfl) j c
  intro b d
  change 3 + (2*Nat.pair (index (Sum.inr (α:=Bits I) b)).val d.toNat + 1) = _
  rw [u.right]

#print axioms BlockOrder.left_tag
#print axioms BlockOrder.right_tag
end FreeNet.Distributed.Twelve.ShellScale.Schedule
