import SolverContactRadiusSearch
import SolverRunSearch

namespace FiniteDrawing.FiniteZero.ContactRadius.Axes
open Complexity Bridge.Workspace LeanCanny.ETR Set Thom
open ConvexUnfolding SectionE.RegisteredPairMaps
open Bridge.SourceSpace (Bits)
open Bridge.Emit (ones)
open SingleCut (Reach)
open scoped Classical
noncomputable section

def address {n d : ℕ} {A : Fin n → Poly} {P : Term} (w : ℕ) (i : Labels P d A) : Bits w :=
  ⟨counter w i.val.val,counter_length _ _⟩

theorem value_address {n d w : ℕ} {A : Fin n → Poly} {P : Term}
    (bound : Param.tagBound n d ≤ 2^w) (i : Labels P d A) :
    Bridge.Controller.value (address w i).val = i.val.val :=
  counter_value (i.val.isLt.trans_le bound)

theorem address_inj {n d w : ℕ} {A : Fin n → Poly} {P : Term}
    (bound : Param.tagBound n d ≤ 2^w) :
    Function.Injective (address (P:=P) (A:=A) (d:=d) w) := by
  intro i j eq
  refine Subtype.ext (Fin.ext ?_)
  rw [← value_address bound i,← value_address bound j,eq]

theorem address_eq {n d w : ℕ} {A : Fin n → Poly} {P : Term}
    (bound : Param.tagBound n d ≤ 2^w) (i : Labels P d A) (z : Bits w) :
    address w i = z ↔ i.val.val = Bridge.Controller.value z.val := by
  constructor
  · intro e
    rw [← value_address bound i,e]
  · intro e
    apply Subtype.ext
    have a := counter_roundtrip z.val
    rw [z.property,← e] at a
    exact a.symm

namespace Atlas
variable {X : Type} {s : X → Word} {n d w : X → ℕ} {P : X → Term}
    {A : ∀ x, Fin (n x) → Poly}
    {E : ∀ x, Labels (P x) (d x) (A x) → Labels (P x) (d x) (A x) → Prop}

def EdgeRead (s : X → Word)
    (E : ∀ x, Labels (P x) (d x) (A x) → Labels (P x) (d x) (A x) → Prop) :=
  ∀ {Y : Type} {t : Y → Word} (x : Y → X)
    (i j : ∀ y, Labels (P (x y)) (d (x y)) (A (x y))),
    Space t (fun y => s (x y)) → Short t (fun y => (i y).val.val) →
      Short t (fun y => (j y).val.val) → Space t (fun y => [decide (E (x y) (i y) (j y))])

variable (h : Atlas s n d P A)
include h

theorem image_space {u v : ∀ x, Bits (w x)}
    (wide : ∀ x, Param.tagBound (n x) (d x) ≤ 2^(w x))
    (hu : Space s (fun x => (u x).val)) (hv : Space s (fun x => (v x).val))
    (read : EdgeRead s E) :
    Space s (fun x => [decide (Param.imageEdge (address (w x)) (E x) (u x) (v x))]) := by
  let matchAt (x : X) (i j : Labels (P x) (d x) (A x)) :=
    i.val.val = Bridge.Controller.value (u x).val ∧
    j.val.val = Bridge.Controller.value (v x).val ∧ E x i j
  have run : Space s (fun x => [decide (∃ i j, matchAt x i j)]) := by
    apply h.exists_label (fun x i => ∃ j, matchAt x i j)
    intro Y t x i ctx hi
    apply (h.lift x ctx).exists_label (fun y j => matchAt (x y) (i y) j)
    intro Z r y j link hj
    have master := ctx.lift y link
    have left := (hi.lift y link).eq_bit (Short.ofWord (hu.lift (x ∘ y) master))
    have right := hj.eq_bit (Short.ofWord (hv.lift (x ∘ y) master))
    have active := read (x ∘ y) (fun z => i (y z)) j master (hi.lift y link) hj
    apply (left.andDecide (right.andDecide active)).change
    intro z
    simp only [List.cons.injEq,and_true]
    apply bit_equal
    rfl
  apply run.change
  intro x
  simp only [List.cons.injEq,and_true]
  apply bit_equal
  simp only [Param.imageEdge,matchAt,address_eq (wide x)]

theorem machine (read : EdgeRead s E)
    (wide : ∀ x, Param.tagBound (n x) (d x) ≤ 2^(w x)) :
    ∃ e : Bridge.Succinct.Edge, Bridge.Succinct.Admissible e ∧
      ∀ x, ∀ i j : Bits (w x), e (s x) i.val j.val = true ↔
        Param.imageEdge (address (w x)) (E x) i j := by
  apply Space.edge (p:=fun x => Param.imageEdge (address (w x)) (E x))
  have q : Space (requestCode s w)
      (fun z => pairWords (s z.1) (pairWords z.2.1.val z.2.2.val)) := Space.id _
  apply (h.lift Sigma.fst q.fstField).image_space
    (u:=fun z => z.2.1) (v:=fun z => z.2.2) (fun z => wide z.1)
    q.sndField.fstField q.sndField.sndField
  intro Y t x i j ctx hi hj
  exact read (fun y => (x y).1) i j (q.fstField.lift x ctx) hi hj

theorem reach_space {i j : ∀ x, Labels (P x) (d x) (A x)}
    (read : EdgeRead s E) (hi : Short s (fun x => (i x).val.val))
    (hj : Short s (fun x => (j x).val.val)) :
    Space s (fun x => [decide (Reach (E x) (i x) (j x))]) := by
  obtain ⟨u,hu,eu⟩ := h.count
  let b (x : X) := (u x).length
  have wide (x : X) : Param.tagBound (n x) (d x) ≤ 2^(b x) :=
    (eu x).symm.le.trans (counter_bound _).le
  obtain ⟨e,ok,eq⟩ := h.machine read wide
  apply (Bridge.Succinct.search_space e ok
    (fun x => address (b x) (i x)) (fun x => address (b x) (j x)) (Space.id s)
    (hi.field hu.unaryLength) (hj.field hu.unaryLength)).change
  intro x
  have law : (fun a b' : Bits (b x) => e (s x) a.val b'.val = true) =
      Param.imageEdge (address (b x)) (E x) :=
    funext fun a => funext fun b' => propext (eq x a b')
  simp only [List.cons.injEq,and_true]
  rw [Bool.eq_iff_iff,decide_eq_true_eq,Bridge.Succinct.answer_ok,law]
  exact Param.reach_image (address_inj (wide x)) _ _ _

end Atlas
#print axioms Atlas.reach_space
end
end FiniteDrawing.FiniteZero.ContactRadius.Axes
