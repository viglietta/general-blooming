import SolverContactRadiusCatalog
import SolverContactRadiusReads

namespace FiniteDrawing.FiniteZero.ContactRadius.Axes
open Complexity Bridge.Workspace LeanCanny.ETR Set Thom
open Bridge.Emit (ones)
open ConvexUnfolding Bridge.GateInit
open FiniteDrawing.Compile.Serial (beginNode one_eq)
open SectionTerms (locus)
open scoped Classical
noncomputable section

abbrev Labels {n : ℕ} (P : Term) (d : ℕ) (A : Fin n → Poly) :=
  {i : Fin (Param.tagBound n d) // used P d A i.val}

def sample {n : ℕ} (P : Term) (d : ℕ) (A : Fin n → Poly) (i : Labels P d A) :=
  point d A i.val.val

variable {X : Type} {s : X → Word} {n d j : X → ℕ} {P : X → Term}
    {A : ∀ x, Fin (n x) → Poly}

theorem bit_equal {P Q : Prop} {dp : Decidable P} {dq : Decidable Q} (h : P ↔ Q) :
    @decide P dp = @decide Q dq := by
  cases propext h
  rw [Subsingleton.elim dp dq]

namespace Atlas
variable (h : Atlas s n d P A)
include h

theorem samples (x : X) :
    Shell.Samples (locus (n x) (P x)) (sample (P x) (d x) (A x)) where
  valid i := i.property.2
  cover z hz := by
    obtain ⟨j,lt,ok,p⟩ := h.hits x z hz
    exact ⟨⟨⟨j,lt⟩,ok⟩,p⟩

theorem used_space (hj : Short s j) :
    Space s (fun x => [decide (used (P x) (d x) (A x) (j x))]) := by
  let ok (x : X) := valid (d x) (A x) (j x)
  have atlas := h.lift (t:=fun y : Subtype ok => s y.val) Subtype.val (Space.id _)
  let z (y : Subtype ok) := point (d y.val) (A y.val) (j y.val)
  have read : VectorRead (n:=fun y : Subtype ok => n y.val) (fun y => s y.val) z := by
    intro Y t x i ctx hi
    exact atlas.reader (hj.pull Subtype.val) (fun y => y.property) x i ctx hi
  have formula : Space s (fun x => (Formula.eqZero (P x)).toData.toBits) := by
    apply (((Space.poly (const_poly (beginNode 1))).cat h.poly).cat
      (Space.poly (const_poly [true]))).change
    exact fun x => one_eq 1 (P x).toData
  have test := Form.holds_space (z:=z) read atlas.dim (formula.pull Subtype.val)
  apply (Space.whenTrue (p:=ok) (h.valid_space hj) test).change
  intro x
  by_cases a : ok x
  · have b : valid (d x) (A x) (j x) := a
    rw [dite_eq_left a]
    simp only [List.cons.injEq,and_true]
    apply bit_equal
    exact ⟨fun q => ⟨b,q⟩,fun h => h.2⟩
  · have b : ¬valid (d x) (A x) (j x) := a
    simp [a,used,b]

theorem sample_read {i : ∀ x, Labels (P x) (d x) (A x)}
    (hi : Short s (fun x => (i x).val.val)) :
    VectorRead (n:=n) s (fun x => sample (P x) (d x) (A x) (i x)) := by
  intro Y t x j ctx hj
  exact h.reader hi (fun x => (i x).property.1) x j ctx hj

theorem count : Short s (fun x => Param.tagBound (n x) (d x)) :=
  Param.tagBound_space h.dim h.degree

theorem exists_label (W : ∀ x, Labels (P x) (d x) (A x) → Prop)
    [∀ x, DecidablePred (W x)] (test : ∀ {Y : Type} {t : Y → Word} (x : Y → X)
      (i : ∀ y, Labels (P (x y)) (d (x y)) (A (x y))),
      Space t (fun y => s (x y)) → Short t (fun y => (i y).val.val) →
        Space t (fun y => [decide (W (x y) (i y))])) :
    Space s (fun x => [decide (∃ i, W x i)]) := by
  let good (x : X) j := j < Param.tagBound (n x) (d x) ∧ used (P x) (d x) (A x) j
  let active (x : X) j (e : good x j) : Labels (P x) (d x) (A x) := ⟨⟨j,e.1⟩,e.2⟩
  let scan (x : X) j := ∃ e : good x j, W x (active x j e)
  have run := h.count.exists_lt scan (by
    intro Y t x j ctx hj
    let yes (y : Y) := good (x y) (j y)
    have g := h.lift x ctx
    have bit : Space t (fun y => [decide (yes y)]) := by
      apply ((hj.lt_bit g.count).andDecide (g.used_space hj)).change
      intro y
      simp only [List.cons.injEq,and_true]
      apply bit_equal
      rfl
    have eval := test (fun y : Subtype yes => x y.val)
      (fun y => active _ _ y.property) (ctx.pull Subtype.val) (hj.pull Subtype.val)
    apply (Space.whenTrue (p:=yes) bit eval).change
    intro y
    by_cases e : yes y
    · rw [dite_eq_left e]
      simp only [List.cons.injEq,and_true]
      apply bit_equal
      exact ⟨fun q => ⟨e,q⟩,fun ⟨_,q⟩ => q⟩
    · have bad : ¬scan (x y) (j y) := fun ⟨t,_⟩ => e t
      simp [e,bad])
  apply run.change
  intro x
  simp only [List.cons.injEq,and_true]
  apply bit_equal
  constructor
  · rintro ⟨j,_,e,q⟩
    exact ⟨active x j e,q⟩
  · rintro ⟨i,q⟩
    exact ⟨i.val.val,i.val.isLt,⟨i.val.isLt,i.property⟩,q⟩

end Atlas
#print axioms Atlas.samples
#print axioms Atlas.sample_read
#print axioms Atlas.exists_label
end
end FiniteDrawing.FiniteZero.ContactRadius.Axes
