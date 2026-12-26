import SolverShellShiftVector
import BitPhysicalFile

noncomputable section
namespace FreeNet.Distributed.Twelve.ShellScale.Code
open Complexity ConvexUnfolding
open FiniteDrawing.Binary
open FiniteDrawing.Compile.Serial (Computes)
open SectionF.RegisteredListFold (encodeList)
open SaddleKin (V)
open scoped Classical
set_option maxHeartbeats 350000

variable {Ω : Type} {s : Ω → Word} {p q : Ω → V}

theorem VectorData.expressions (a : VectorData s p) :
    ∃ u : Ω → Vec, Computes s (fun x => encodeVec (u x)) ∧
      ∀ x, point (u x) = SaddleKin.coords (p x) := by
  obtain ⟨f,hf,ef⟩ := a.fst
  obtain ⟨g,hg,eg⟩ := a.snd
  obtain ⟨h,hh,eh⟩ := a.thd
  exact ⟨fun x => (f x,g x,h x),hf.pair (hg.pair hh),
    fun x => Prod.ext (ef x) (Prod.ext (eg x) (eh x))⟩

theorem sample (a : VectorData s p) (b : VectorData s q) :
    ∃ u : Ω → Sample, Computes s (fun x => encodeSample (u x)) ∧
      ∀ x, coords (u x) = (SaddleKin.coords (p x),SaddleKin.coords (q x)) := by
  obtain ⟨f,hf,ef⟩ := a.expressions
  obtain ⟨g,hg,eg⟩ := b.expressions
  exact ⟨fun x => (f x,g x),hf.pair hg,fun x => Prod.ext (ef x) (eg x)⟩

private theorem framed {J : Type} (f : J → Word) (l : List J) :
    l.flatMap (fun i => pairWords (f i) []) = encodeList (l.map f) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [List.flatMap_cons,ih,List.map_cons,encodeList]
    simp [pairWords,List.append_assoc]

variable {A : Ω → Type} {c : ∀ x, A x → Word} {l : ∀ x, List (A x)}

theorem encodeMap (f : ∀ x, A x → Word)
    (a : Computes s (fun x => encodeList ((l x).map (c x))))
    (b : Computes (Computes.extend s c) (fun y => f y.1 y.2)) :
    Computes s (fun x => encodeList ((l x).map (f x))) :=
  (Computes.many (fun x i => pairWords (f x i) []) a
    (b.pair (Computes.const _ []))).change fun _ => framed _ _

theorem rows (start stop : ∀ x, A x → V)
    (a : Computes s (fun x => encodeList ((l x).map (c x))))
    (b : VectorData (Computes.extend s c) (fun y => start y.1 y.2))
    (d : VectorData (Computes.extend s c) (fun y => stop y.1 y.2)) :
    ∃ u : Ω → List Sample, Computes s (fun x => pack encodeSample (u x)) ∧
      ∀ x, (u x).map coords = (l x).map (fun i =>
        (SaddleKin.coords (start x i),SaddleKin.coords (stop x i))) := by
  obtain ⟨f,h,e⟩ := sample b d
  refine ⟨fun x => (l x).map (fun i => f ⟨x,i⟩),?_,?_⟩
  · apply (encodeMap (fun x i => encodeSample (f ⟨x,i⟩)) a h).change
    intro x
    simp only [pack,List.map_map,Function.comp_def]
  · intro x
    simp only [List.map_map,Function.comp_def,e]

#print axioms sample
#print axioms rows
end FreeNet.Distributed.Twelve.ShellScale.Code
