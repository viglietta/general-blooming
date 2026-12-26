import SolverPieces
import SolverEnumeration

namespace FiniteDrawing.Signs
open LeanCanny.ETR Set
open Bridge.SourceSpace (Bits)
open Bridge.Emit (ones ones_length)

def mark (w : ℕ) (b : Bool) : Bits (w+2) :=
  ⟨true :: b :: ones w,by rw [List.length_cons,List.length_cons,ones_length]⟩

@[simp] theorem mark_val (w : ℕ) (b : Bool) :
    (mark w b).val = true :: b :: ones w := rfl

theorem mark_ne (w : ℕ) : mark w false ≠ mark w true := by
  intro e
  have := congrArg Subtype.val e
  simp at this

def anchor (n : ℕ) (f : Formula) (x : Fin n → ℝ) :=
  {z | x ∈ accepted n f ∧ z ∈ shadow n f x}

variable {n w : ℕ} {f : Formula}
theorem anchor_eq {x : Fin n → ℝ} (hx : x ∈ accepted n f) :
    anchor n f x = shadow n f x :=
  Set.ext fun _ => ⟨fun e => e.2,fun e => ⟨hx,e⟩⟩

theorem anchor_sample (x : Fin n → ℝ) (hx : (anchor n f x).Nonempty) :
    ∃ a ∈ accepted n f, anchor n f x = shadow n f a :=
  ⟨x,hx.choose_spec.1,anchor_eq hx.choose_spec.1⟩

def ordinary (i : Bits w) : Bits (w+2) :=
  ⟨false :: false :: i.val,by rw [List.length_cons,List.length_cons,i.property]⟩
def payload (i : Bits (w+2)) : Bits w :=
  ⟨i.val.tail.tail,by rw [List.length_tail,List.length_tail,i.property]; omega⟩

def marked (U : Bits w → Set (Fin n → ℝ)) (f : Formula) (a b : Fin n → ℝ)
    (i : Bits (w+2)) : Set (Fin n → ℝ) :=
  if i.val.headD false then
    if i.val.tail.headD false then anchor n f b else anchor n f a
  else U (payload i)

theorem add_marks {U : Bits w → Set (Fin n → ℝ)}
    (H : Pieces n f U (fun i j => incident (U i) (U j))) (a b : Fin n → ℝ) :
    ∃ V : Bits (w+2) → Set (Fin n → ℝ), Pieces n f V (fun i j => incident (V i) (V j)) ∧
      V (mark w false) = anchor n f a ∧ V (mark w true) = anchor n f b := by
  refine ⟨marked U f a b,⟨?_,?_,fun _ _ => Iff.rfl⟩,rfl,rfl⟩
  · intro x hx
    obtain ⟨i,hi⟩ := H.total x hx
    exact ⟨ordinary i,hi⟩
  · intro i
    unfold marked
    split
    · split
      · exact anchor_sample b
      · exact anchor_sample a
    exact H.sample (payload i)

#print axioms add_marks
#print axioms mark_ne
end FiniteDrawing.Signs
