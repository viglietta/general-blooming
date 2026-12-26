import SolverBandValid
import SolverBandNodes
import SolverPolarFormula

namespace Bridge.Workspace.Param
open Complexity FiniteDrawing.FiniteZero Thom Sweep
open scoped Classical
noncomputable section

def ValidBand (D : ℕ) (q : Poly) (i j : ℕ) :=
  ∃ b : Span q, (cutIndex D q ⟨b.val.lo,b.val.lo_root⟩).val = i ∧
    (cutIndex D q ⟨b.val.hi,b.val.hi_root⟩).val = j

def Intervening (D : ℕ) (q : Poly) (i j k : ℕ) :=
  occupied D q.coeff (Thom.modulus D q.coeff) k ∧
    rootAt D q.coeff i < rootAt D q.coeff k ∧ rootAt D q.coeff k < rootAt D q.coeff j

section
variable {q : Poly} {D i j : ℕ}

def ValidBand.span (h : ValidBand D q i j) : Span q := Classical.choose h

theorem ValidBand.fields (h : ValidBand D q i j) :
    (cutIndex D q ⟨h.span.val.lo,h.span.val.lo_root⟩).val = i ∧
    (cutIndex D q ⟨h.span.val.hi,h.span.val.hi_root⟩).val = j := Classical.choose_spec h

theorem ValidBand.endpoints (h : ValidBand D q i j) (nz : q ≠ 0) (le : natDegree q ≤ D) :
    rootAt D q.coeff i = h.span.val.lo ∧ rootAt D q.coeff j = h.span.val.hi := by
  constructor
  · exact (congrArg (rootAt D q.coeff) h.fields.1.symm).trans (cutIndex_read nz le _)
  · exact (congrArg (rootAt D q.coeff) h.fields.2.symm).trans (cutIndex_read nz le _)

theorem ValidBand.read (h : ValidBand D q i j) (nz : q ≠ 0) (le : natDegree q ≤ D) :
    ∃ b : Span q, rootAt D q.coeff i = b.val.lo ∧ rootAt D q.coeff j = b.val.hi :=
  ⟨h.span,h.endpoints nz le⟩

theorem ValidBand.unique (h : ValidBand D q i j) (nz : q ≠ 0) (le : natDegree q ≤ D)
    {b : Span q} (lo : (cutIndex D q ⟨b.val.lo,b.val.lo_root⟩).val = i)
    (hi : (cutIndex D q ⟨b.val.hi,b.val.hi_root⟩).val = j) : h.span = b := by
  apply Subtype.ext
  exact Band.ext
    (congrArg Subtype.val (cutIndex_injective nz le (Fin.ext (h.fields.1.trans lo.symm))))
    (congrArg Subtype.val (cutIndex_injective nz le (Fin.ext (h.fields.2.trans hi.symm))))

theorem cut_occupied (le : natDegree q ≤ D) (x : {v | q.eval v = 0}) :
    occupied D q.coeff (Thom.modulus D q.coeff) (cutIndex D q x).val :=
  ⟨x.val,by rw [← eval_value le]; exact x.property,rfl⟩

theorem validBand_iff (nz : q ≠ 0) (le : natDegree q ≤ D) :
    ValidBand D q i j ↔ occupied D q.coeff (Thom.modulus D q.coeff) i ∧
      occupied D q.coeff (Thom.modulus D q.coeff) j ∧ rootAt D q.coeff i < rootAt D q.coeff j ∧
      ¬ ∃ k < SignHash.width D, Intervening D q i j k := by
  constructor
  · intro h
    obtain ⟨l,r⟩ := h.endpoints nz le
    refine ⟨h.fields.1 ▸ cut_occupied le ⟨h.span.val.lo,h.span.val.lo_root⟩,
      h.fields.2 ▸ cut_occupied le ⟨h.span.val.hi,h.span.val.hi_root⟩,
      by rw [l,r]; exact h.span.property,?_⟩
    rintro ⟨k,_,ok,lt,gt⟩
    rw [l] at lt
    rw [r] at gt
    exact h.span.val.clear _ ⟨lt,gt⟩ ((eval_value le _).trans (rootAt_spec ok).1)
  · rintro ⟨lo,hi,lt,free⟩
    have l := rootAt_spec lo
    have r := rootAt_spec hi
    have clear : ∀ v ∈ Set.Ioo (rootAt D q.coeff i) (rootAt D q.coeff j), q.eval v ≠ 0 := by
      intro v hv root
      apply free
      let p : {v | q.eval v = 0} := ⟨v,root⟩
      refine ⟨_,(cutIndex D q p).isLt,cut_occupied le p,?_⟩
      rw [cutIndex_read nz le p]
      exact hv
    exact ⟨⟨⟨_,_,lt.le,(eval_value le _).trans l.1,(eval_value le _).trans r.1,clear⟩,lt⟩,
      l.2,r.2⟩

end

section
variable {X : Type} {s : X → Word} {q : X → Poly} {D i j : X → ℕ}

theorem validBand_space (hq : PolyAccess s q) (hD : Short s D)
    (le : ∀ x, natDegree (q x) ≤ D x) (nz : ∀ x, q x ≠ 0)
    (hi : Short s i) (hj : Short s j) :
    Space s (fun x => [decide (ValidBand (D x) (q x) (i x) (j x))]) := by
  have gap : Space s (fun x => [decide (∃ k < SignHash.width (D x),
      Intervening (D x) (q x) (i x) (j x) k)]) := by
    apply (width_space hD).exists_lt (fun x k => Intervening (D x) (q x) (i x) (j x) k)
    intro Y u x k ctx hk
    have h := hq.lift x ctx
    have d := hD.lift x ctx
    have deg := fun y => le (x y)
    have ne := fun y => nz (x y)
    have yes := h.root_occupied d deg ne hk
    have a := h.root_lt d deg ne (hi.lift x ctx) hk
    have b := h.root_lt d deg ne hk (hj.lift x ctx)
    apply (yes.andDecide (a.andDecide b)).change
    intro y
    simp only [List.cons.injEq,and_true]
    rw [Bool.eq_iff_iff,decide_eq_true_eq,decide_eq_true_eq,Intervening]
  have left := hq.root_occupied hD le nz hi
  have right := hq.root_occupied hD le nz hj
  have less := hq.root_lt hD le nz hi hj
  apply (left.andDecide (right.andDecide (less.andDecide gap.notDecide))).change
  intro x
  simp only [List.cons.injEq,and_true]
  rw [Bool.eq_iff_iff,decide_eq_true_eq,decide_eq_true_eq,validBand_iff (nz x) (le x)]

end
end
#print axioms validBand_space
#print axioms ValidBand.read
end Bridge.Workspace.Param
