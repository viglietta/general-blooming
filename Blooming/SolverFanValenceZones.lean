import SolverFanValenceNames

noncomputable section
namespace TriangleTree.Growth.Valence
open Set
open scoped Classical
set_option maxHeartbeats 325000
set_option maxRecDepth 4096
variable {α β κ ι : Type}

open Book.Jacket Book.Jacket.Casing Book.Clear.Order.Layout
open Blade.Joint (Corner)
open Fill (hubs rays)
variable {n : ℕ}

open Book Book.Output Cover Ports
open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open Comparisons Comparisons.Wing FanSample
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 100000
variable {k : ℕ} (I : SingleCut.Instance k)

theorem side_member {m a : ℕ} (h : a < m) {i : Fin (m+1)}
    (t : i.val = a ∨ i.val = a+1) :
    i ∈ range (endpoint (⟨a,by omega⟩ : Fin (m+1))) := by
  rcases t with t|t
  · exact ⟨false,Fin.ext t.symm⟩
  have v : (⟨a,by omega⟩ : Fin (m+1)) ≠ Fin.last m := fun e => h.ne (congrArg Fin.val e)
  refine ⟨true,Fin.ext ?_⟩
  change (⟨a,by omega⟩+1 : Fin (m+1)).val = _
  rw [Fin.val_add_one,ite_eq_right v,t]

theorem right_low (j : RightIndex I) (h : j.val < 2*Fintype.card (B I)) :
    rightID I j = .inr (.inr ⟨j.val,by omega⟩) := by
  unfold rightID
  dsimp only
  rw [dite_eq_left h]

theorem row_kind (i : A I) {x : Identifier I} (h : x ∈ (row I i).Zone) :
    (∃ j, x = .inl (.inl ⟨i,j⟩)) ∨
    (∃ j, x = leftID I j ∧ (j.val = 2*(orderL I i).val ∨ j.val = 2*(orderL I i).val+1)) := by
  change x ∈ range (rowID I i) at h
  obtain ⟨j,rfl⟩ := h
  unfold rowID
  split
  · exact .inr ⟨_,rfl,.inl rfl⟩
  split
  · exact .inr ⟨_,rfl,.inr rfl⟩
  exact .inl ⟨_,rfl⟩

theorem col_kind (i : B I) {x : Identifier I} (h : x ∈ (col I i).Zone) :
    (∃ j, x = .inl (.inr ⟨i,j⟩)) ∨
    (∃ j, x = rightID I j ∧ (j.val = 2*(orderR I i).val ∨ j.val = 2*(orderR I i).val+1)) := by
  change x ∈ range (colID I i) at h
  obtain ⟨j,rfl⟩ := h
  unfold colID
  split
  · exact .inr ⟨_,rfl,.inr rfl⟩
  split
  · exact .inr ⟨_,rfl,.inl rfl⟩
  exact .inl ⟨_,rfl⟩

theorem row_unique {i j : A I} {x : Identifier I}
    (a : x ∈ (row I i).Zone) (b : x ∈ (row I j).Zone) : i = j := by
  rcases row_kind I i a with ⟨u,rfl⟩|⟨p,rfl,h⟩ <;>
    rcases row_kind I j b with ⟨v,e⟩|⟨q,e,k⟩
  · exact congrArg Sigma.fst (Sum.inl.inj (Sum.inl.inj e))
  · cases e
  · cases e
  have l := leftID_inj I e
  subst q
  exact (orderL I).injective (Fin.ext (by omega))

theorem right_not_sample (j : RightIndex I) (p : Fans I) :
    rightID I j ≠ .inl p := by
  unfold rightID leftID
  dsimp only
  split_ifs <;> simp

theorem col_unique {i j : B I} {x : Identifier I}
    (a : x ∈ (col I i).Zone) (b : x ∈ (col I j).Zone) : i = j := by
  rcases col_kind I i a with ⟨u,rfl⟩|⟨p,rfl,h⟩ <;>
    rcases col_kind I j b with ⟨v,e⟩|⟨q,e,k⟩
  · exact congrArg Sigma.fst (Sum.inr.inj (Sum.inl.inj e))
  · exact (right_not_sample I _ _ e.symm).elim
  · exact (right_not_sample I _ _ e).elim
  have l := rightID_inj I e
  subst q
  exact (orderR I).injective (Fin.ext (by omega))

theorem spinal {i : LeftIndex I} {j : RightIndex I} (e : leftID I i = rightID I j) :
    (i.val = 2*Fintype.card (A I)+1 ∨ i.val = 2*Fintype.card (A I)+2) ∧
    (j.val = 2*Fintype.card (B I) ∨ j.val = 2*Fintype.card (B I)+1) := by
  unfold rightID leftID at e
  dsimp only at e
  split_ifs at e <;> simp [Fin.ext_iff] at e <;> omega

theorem row_disjoint (i : A I) {x : Identifier I}
    (a : x ∈ (row I i).Zone) (b : x ∈ (right I).Zone) : False := by
  change x ∈ range (rightID I) at b
  obtain ⟨j,rfl⟩ := b
  rcases row_kind I i a with ⟨_,e⟩|⟨p,e,h⟩
  · exact right_not_sample I _ _ e
  have v := (spinal I e.symm).1
  omega

theorem col_disjoint (i : B I) {x : Identifier I}
    (a : x ∈ (col I i).Zone) (b : x ∈ (left I).Zone) : False := by
  change x ∈ range (leftID I) at b
  obtain ⟨j,rfl⟩ := b
  rcases col_kind I i a with ⟨_,e⟩|⟨p,e,h⟩
  · cases e
  have v := (spinal I e).2
  omega

theorem blade_disjoint (i : A I) (j : B I) {x : Identifier I}
    (a : x ∈ (row I i).Zone) (b : x ∈ (col I j).Zone) : False := by
  rcases col_kind I j b with ⟨_,e⟩|⟨p,e,_⟩
  · rcases row_kind I i a with ⟨_,w⟩|⟨_,w,_⟩ <;> rw [e] at w <;> cases w
  exact row_disjoint I i a (show x ∈ range (rightID I) from ⟨p,e.symm⟩)

#print axioms spinal
#print axioms blade_disjoint
end TriangleTree.Growth.Valence
