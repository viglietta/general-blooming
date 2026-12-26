import SolverTriangularSerialWingAddress

noncomputable section
namespace TriangleTree.Book.Output
open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open FreeNet.Distributed.Twelve.ShellScale.Code
open Complexity Bridge
open FiniteDrawing.Compile.Serial (Computes)
open Comparisons Comparisons.Wing
open Serial (Listed Layout labels code)
open scoped Classical
set_option maxHeartbeats 185000
set_option synthInstance.maxSize 512
variable {Ω : Type} {s : Ω → Word} {n : Ω → ℕ} {I : ∀ x, SingleCut.Instance (n x)}
    (h : Computes s (fun x => NCLWord.encode (I x))) (ord : ∀ x, Serial.Policy (I x))

include h

theorem rowCode {i : ∀ x, A (I x)} (u : Count s (fun x => (orderL (I x) (i x)).val)) :
    Computes s (fun x => code (i x)) := by
  let d := labels (fun x => A (I x))
  have c := orderL_read (h.weaken d) (i:=fun y => y.2) (Computes.inner s d)
  apply recover (Serial.board h).1 i
  apply (Flag.eq c (u.weaken d)).iff
  intro y
  exact ⟨fun e => (orderL (I y.1)).injective (Fin.ext e),
    fun e => congrArg (fun i => (orderL (I y.1) i).val) e⟩

theorem colCode {i : ∀ x, B (I x)} (u : Count s (fun x => (orderR (I x) (i x)).val)) :
    Computes s (fun x => code (i x)) := by
  let d := labels (fun x => B (I x))
  have c := orderR_read (h.weaken d) (i:=fun y => y.2) (Computes.inner s d)
  apply recover (Serial.board h).2.1 i
  apply (Flag.eq c (u.weaken d)).iff
  intro y
  exact ⟨fun e => (orderR (I y.1)).injective (Fin.ext e),
    fun e => congrArg (fun i => (orderR (I y.1) i).val) e⟩

#print axioms rowCode
#print axioms colCode
end TriangleTree.Book.Output
