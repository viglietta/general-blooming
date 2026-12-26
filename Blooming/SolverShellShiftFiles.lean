import SolverShellShiftRecords

noncomputable section
namespace FreeNet.Distributed.Twelve.ShellScale.Code
open Complexity ConvexUnfolding
open FiniteDrawing.Binary
open FiniteDrawing.Compile.Serial (Computes)
open SectionF.RegisteredListFold (encodeList)
open SaddleKin (V)
open Physical.Drawing (decodeFile round_trip)
open scoped Classical
set_option maxHeartbeats 350000

variable {Ω : Type} {s : Ω → Word} {A : Ω → Type} {c : ∀ x, A x → Word}
  {l : ∀ x, List (A x)} {K : Sigma A → Type} {d : ∀ y, K y → Word}
  {m : ∀ y, List (K y)}

def decodeRows (f : File) := f.map (List.map coords)

theorem file (start stop : ∀ y, K y → V)
    (a : Computes s (fun x => encodeList ((l x).map (c x))))
    (b : Computes (Computes.extend s c) (fun y => encodeList ((m y).map (d y))))
    (p : VectorData (Computes.extend (Computes.extend s c) d)
      (fun z => start z.1 z.2))
    (q : VectorData (Computes.extend (Computes.extend s c) d)
      (fun z => stop z.1 z.2)) :
    ∃ F : Ω → File, Computes s (fun x => code (F x)) ∧
      ∀ x, decodeRows (F x) = (l x).map (fun i => (m ⟨x,i⟩).map (fun j =>
        (SaddleKin.coords (start ⟨x,i⟩ j),SaddleKin.coords (stop ⟨x,i⟩ j)))) := by
  obtain ⟨u,t,e⟩ := rows start stop b p q
  refine ⟨fun x => (l x).map (fun i => u ⟨x,i⟩),?_,?_⟩
  · apply (encodeMap (fun x i => pack encodeSample (u ⟨x,i⟩)) a t).change
    intro x
    simp only [FiniteDrawing.Binary.code,pack,List.map_map,Function.comp_def]
  · intro x
    simp only [decodeRows,List.map_map,Function.comp_def,e]

theorem file_machine (start stop : ∀ y, K y → V)
    (a : Computes s (fun x => encodeList ((l x).map (c x))))
    (b : Computes (Computes.extend s c) (fun y => encodeList ((m y).map (d y))))
    (p : VectorData (Computes.extend (Computes.extend s c) d)
      (fun z => start z.1 z.2))
    (q : VectorData (Computes.extend (Computes.extend s c) d)
      (fun z => stop z.1 z.2)) :
    ∃ machine : Word → Word, PolyTime machine ∧
      ∀ x, ∃ F, decodeFile (machine (s x)) = some F ∧
        decodeRows F = (l x).map (fun i => (m ⟨x,i⟩).map (fun j =>
          (SaddleKin.coords (start ⟨x,i⟩ j),SaddleKin.coords (stop ⟨x,i⟩ j)))) := by
  obtain ⟨F,⟨u,t,h⟩,e⟩ := file start stop a b p q
  exact ⟨u,t,fun x => ⟨F x,by rw [h]; exact round_trip _,e x⟩⟩

#print axioms file_machine
end FreeNet.Distributed.Twelve.ShellScale.Code
