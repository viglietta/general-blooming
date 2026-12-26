import SolverTriangularSerial

noncomputable section
namespace FreeNet.Distributed.Twelve.ShellScale.Code.Serial
open Complexity Bridge.GateInit Bridge.Emit
open FiniteDrawing.Compile.Serial (Computes)
open ConvexUnfolding.SectionF.RegisteredListFold (encodeList)
open scoped Classical
set_option maxHeartbeats 350000
set_option synthInstance.maxSize 512

variable {U : Type}

private def takeIf (p : U → Prop) (l : List U) : List (Subtype p) :=
  l.filterMap fun i => if h : p i then some ⟨i,h⟩ else none

private theorem values (p : U → Prop) (l : List U) :
    (takeIf p l).map Subtype.val = l.filter p := by
  unfold takeIf
  induction l with
  | nil => rfl
  | cons i l ih => by_cases h : p i <;> simp [h,ih]

instance [Layout U] (p : U → Prop) : Layout (Subtype p) where
  all := takeIf p (list U)
  word := fun i => code i.val
  unique := by
    apply List.Nodup.of_map (f:=Subtype.val)
    rw [values]
    exact (nodup U).filter _
  cover := by
    intro i
    have u : i.val ∈ (takeIf p (list U)).map Subtype.val := by
      rw [values]
      exact List.mem_filter.mpr ⟨total _,decide_eq_true i.property⟩
    obtain ⟨j,h,e⟩ := List.mem_map.mp u
    exact (Subtype.ext e : j = i) ▸ h

private theorem serialize [Layout U] (p : U → Prop) (l : List U) :
    l.flatMap (fun i => if p i then pairWords (code i) [] else []) =
      encodeList ((takeIf p l).map code) := by
  change _ = encodeList ((takeIf p l).map (code ∘ Subtype.val))
  rw [← List.map_map,values]
  induction l with
  | nil => rfl
  | cons i l ih =>
    by_cases t : p i
    · rw [List.flatMap_cons,ih]
      simp [t,encodeList,pairWords,List.append_assoc]
    · simp [t,ih]

variable {Ω : Type} {s : Ω → Word} {A : Ω → Type}
  [∀ x, Layout (A x)] [∀ x, SerialTag (A x)]

theorem Listed.subtype (a : Listed s A) (p : ∀ x, A x → Prop)
    (h : Computes (Computes.extend s (labels A)) (fun y => [decide (p y.1 y.2)])) :
    Listed s (fun x => Subtype (p x)) := by
  constructor
  · have t := h.choose ((Computes.inner s (labels A)).pair (Computes.const _ []))
      (Computes.const _ [])
    have b := Computes.many (A:=A) (c:=labels A) (l:=fun x => list (A x))
      (fun x i => if p x i then pairWords (code i) [] else []) a.words
      (t.change (fun y => by simp [List.headD]))
    exact b.change (fun x => serialize (p x) (list (A x)))
  · exact a.tags.lift (fun y : Σ x, Subtype (p x) => ⟨y.1,y.2.val⟩)
      (Computes.source (Computes.extend s (labels (fun x => Subtype (p x)))))

#print axioms Listed.subtype
end FreeNet.Distributed.Twelve.ShellScale.Code.Serial
