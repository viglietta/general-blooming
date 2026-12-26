import SolverSampleChain
import SolverBookPage
import SolverShellShiftChainData

noncomputable section
namespace TriangleTree.FanSample
open SaddleKin Crossing
open scoped Classical
set_option maxHeartbeats 420000
set_option synthInstance.maxSize 512

open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open FreeNet.Distributed.Twelve.ShellScale.Code
open Complexity Bridge
open FiniteDrawing.Compile.Serial (Computes)
open Book.Attach

def previous {m : ℕ} (i : Fin (m+1)) : Fin (m+1) :=
  ⟨i.val - 1,by omega⟩

theorem before_cases {m : ℕ} (C : Chart m) (i : Fin (m+1)) :
    C.before i = if i.val = 0 then C.pivot else C.sample (previous i) := by
  induction i using Fin.cases with
  | zero => simp [C.before_zero]
  | succ j =>
    have p : previous j.succ = j.castSucc := by ext; simp [previous]
    simp [C.before_succ,p]

variable {Ω : Type} {s : Ω → Word} {m : Ω → ℕ} {C : ∀ x, Chart (m x)}

structure ChartData (s : Ω → Word) (C : ∀ x, Chart (m x)) : Prop where
  apex : VectorData s (fun x => (C x).apex)
  pivot : VectorData s (fun x => (C x).pivot)
  sample : ∀ i : ∀ x, Fin (m x + 1), Count s (fun x => (i x).val) →
    VectorData s (fun x => (C x).sample (i x))

theorem ChartData.lower (h : ChartData s C) {i : ∀ x, Fin (m x + 1)}
    (w : Count s (fun x => (i x).val)) : VectorData s (fun x => (C x).before (i x)) := by
  have q := h.sample (fun x => previous (i x)) (Count.sub w (Count.const s 1))
  have t := Count.eq w (Count.const s 0)
  constructor
  · exact (Scalar.branch t h.pivot.fst q.fst).change fun x => by rw [before_cases]; split <;> rfl
  · exact (Scalar.branch t h.pivot.snd q.snd).change fun x => by rw [before_cases]; split <;> rfl
  exact (Scalar.branch t h.pivot.thd q.thd).change fun x => by rw [before_cases]; split <;> rfl

theorem ChartData.face (h : ChartData s C) {i : ∀ x, Fin (m x + 1)}
    (w : Count s (fun x => (i x).val)) : PageData s (fun x => (C x).chain.face (i x)) :=
  ⟨h.apex,h.lower (i:=i) w,h.sample i w⟩

#print axioms ChartData.face

end TriangleTree.FanSample
