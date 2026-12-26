import SolverShellShiftTags

noncomputable section
namespace FreeNet.SerialTag
set_option maxHeartbeats 300000

variable {A : Type} [Fintype A] [SerialTag A] {n p : ℕ}

def order (A : Type) [Fintype A] [SerialTag A] : A ≃ Fin (Fintype.card A) :=
  Equiv.ofBijective rank ((Fintype.bijective_iff_injective_and_card rank).mpr
    ⟨rank_inj,by rw [Fintype.card_fin]⟩)

def pick (room : 2*(n - Fintype.card A) ≤ p) (z : Fin n × Bool) : (A × Bool) ⊕ Fin p :=
  if h : z.1.val < Fintype.card A then .inl ((order A).symm ⟨z.1.val,h⟩,z.2)
  else .inr ⟨2*(z.1.val - Fintype.card A) + z.2.toNat,by
    have u : z.2.toNat ≤ 1 := by cases z.2 <;> decide
    omega⟩

theorem pick_inj (room : 2*(n - Fintype.card A) ≤ p) :
    Function.Injective (pick (A:=A) room) := by
  rintro ⟨i,c⟩ ⟨j,d⟩ h
  by_cases u : i.val < Fintype.card A <;> by_cases v : j.val < Fintype.card A
  · simp only [pick,u,v,dite_eq_left,Sum.inl.injEq,Prod.mk.injEq] at h
    have e := congrArg Fin.val ((order A).symm.injective h.1)
    exact Prod.ext (Fin.ext e) h.2
  · simp [pick,u,v] at h
  · simp [pick,u,v] at h
  · cases c <;> cases d <;> simp [pick,u,v,Fin.ext_iff] at h ⊢ <;> omega

def selector (room : 2*(n - Fintype.card A) ≤ p) : Fin n × Bool ↪ (A × Bool) ⊕ Fin p :=
  ⟨pick room,pick_inj room⟩

theorem pick_stage (room : 2*(n - Fintype.card A) ≤ p) (h : Fintype.card A ≤ n)
    (a : A) (b : Bool) :
    pick room (⟨(rank a).val,(rank a).isLt.trans_le h⟩,b) = .inl (a,b) := by
  rw [pick,dite_eq_left (rank a).isLt]
  change Sum.inl ((order A).symm ((order A) a),b) = _
  rw [Equiv.symm_apply_apply]

theorem pick_spare (room : 2*(n - Fintype.card A) ≤ p) (i : Fin n)
    (u : Fintype.card A ≤ i.val) (b : Bool) :
    (pick (A:=A) room (i,b)) = .inr ⟨2*(i.val - Fintype.card A) + b.toNat,by
      have v : b.toNat ≤ 1 := by cases b <;> decide
      omega⟩ := by
  rw [pick,dite_eq_right (not_lt.mpr u)]

#print axioms pick_inj
#print axioms pick_stage
end FreeNet.SerialTag
