import SolverAxisTag
import SolverAxisInterval

namespace Bridge.Workspace.Param
open LeanCanny.ETR FiniteDrawing.FiniteZero Thom Sweep Set
open SectionTerms (locus onVector)
noncomputable section

variable {n M N D : ℕ} {P h : Term} {g : Fin n → Polar.Table}
    {a b v : ℝ} {q : Poly}

def cutIndex (D : ℕ) (q : Poly) (x : {t | q.eval t = 0}) : Fin (SignHash.width D) :=
  ⟨_,root_label_lt D q.coeff x.val⟩

theorem cutIndex_read (nz : q ≠ 0) (le : natDegree q ≤ D) (x : {t | q.eval t = 0}) :
    rootAt D q.coeff (cutIndex D q x).val = x.val := by
  have r := x.property
  change q.eval x.val = 0 at r
  rw [eval_value le] at r
  exact rootAt_eq (coeff_ne nz le) r rfl

theorem cutIndex_injective (nz : q ≠ 0) (le : natDegree q ≤ D) :
    Function.Injective (cutIndex D q) := by
  intro x y e
  apply Subtype.ext
  rw [← cutIndex_read nz le x,← cutIndex_read nz le y,e]

def usedTags (P h : Term) (M N : ℕ) (g : Fin n → Polar.Table) (v : ℝ) :
    Set (Fin (tagBound n N)) :=
  {i | Live P h M N g v (unpackTag M N g i.val) ∧
    packTag M N g (unpackTag M N g i.val) = i}

def interiorEquiv (P h : Term) (M N : ℕ) (g : Fin n → Polar.Table) (v : ℝ) :
    Interior P h M N g v ≃ usedTags P h M N g v where
  toFun j := ⟨packTag M N g j.val,by
    unfold usedTags
    simp only [mem_ofPred_eq,unpack_packTag]
    exact ⟨j.property,trivial⟩⟩
  invFun i := ⟨unpackTag M N g i.val.val,i.property.1⟩
  left_inv j := Subtype.ext (unpack_packTag _ _ _ _)
  right_inv i := Subtype.ext i.property.2

namespace Interval
variable (u : Interval P h M N g a b v)

def byIndex (j : usedTags P h M N g v) : Track (locus n P) (onVector n h) :=
  u.track ((interiorEquiv P h M N g v).symm j)

theorem indexed_edges (j : usedTags P h M N g v) :
    (u.byIndex j).lo = a ∧ (u.byIndex j).hi = b := ⟨rfl,rfl⟩

theorem indexed_samples : Track.Samples u.byIndex (Ioo a b) v := by
  intro x hx
  obtain ⟨i,levels,hit⟩ := u.samples_all x hx
  refine ⟨interiorEquiv P h M N g v i,?_⟩
  rw [byIndex,Equiv.symm_apply_apply]
  exact ⟨levels,hit⟩

end Interval

open Complexity
open Emit (ones)

theorem canonical_bit {X : Type} {s : X → Word} {n M N i : X → ℕ}
    {g : ∀ x, Fin (n x) → Polar.Table}
    (hn : Space s (fun x => ones (n x))) (hM : Short s M) (hN : Short s N)
    (hg : AxisAccess s g) (hi : Short s i) :
    Space s (fun x => [decide ((packTag (M x) (N x) (g x)
      (unpackTag (M x) (N x) (g x) (i x))).val = i x)]) :=
  (packTag_space (M:=M) (g:=g) (u:=fun x => unpackTag (M x) (N x) (g x) (i x))
    hn hN (tag_access hM hN hg hi)).eq_bit hi

#print axioms canonical_bit
#print axioms cutIndex_injective
#print axioms Interval.indexed_samples
end
end Bridge.Workspace.Param
