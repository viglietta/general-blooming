import SourceSpace
import Bridge.SourceHardness
import Complexity.Composition
import CompilePolynomial

namespace Bridge.TapeSpace
open Complexity

private theorem raiseTrace {f : Word → Word} {b : Bool} {w : Word} {n m : ℕ}
    (h : Cycle.Trace f n w b) (le : n ≤ m) : Cycle.Trace f m w b := by
  induction h with
  | finish a c => exact .finish (a.trans le) c
  | next a c _ ih => exact .next (a.trans le) c ih

theorem preimage {L : Language} {f : Word → Word} (h : InPSPACE L)
    (p : PolyTime f) : InPSPACE (fun w => L (f w)) := by
  obtain ⟨g,hg,spec⟩ := TwoRows.language_hard L h
  let t := g ∘ f
  have fast : PolyTime t := hg.comp p
  obtain ⟨a,k,ht⟩ := polyTime_output_length fast
  obtain ⟨c,d,hb⟩ := SourceSpace.budget_poly
  have eq : (fun w => L (f w)) = fun w => SourceSpace.graph (t w) = true := by
    funext w
    exact propext ((spec _).trans (SourceSpace.graph_iff _).symm)
  rw [eq]
  exact Cycle.space (SourceSpace.boot_poly.comp fast) SourceSpace.cycle_poly
    ((PolynomialBound.power c d).comp (PolynomialBound.power a k))
    (fun w => raiseTrace (SourceSpace.trace (t w)) ((hb _).trans (powerBound_mono _ _ (ht w))))

theorem of_reduction {A B : Language} (hB : InPSPACE B) (h : PolyRed A B) : InPSPACE A := by
  obtain ⟨f,hf,ok⟩ := h
  rw [show A = (fun w => B (f w)) from funext (fun w => propext (ok w))]
  exact preimage hB hf

#print axioms preimage
end Bridge.TapeSpace

namespace FiniteDrawing.Compile
open Complexity SaddleShell Bridge.TapeSpace
open LeanCanny.Connectivity

theorem membership_of_machines (r : ContactPolicy) (s : Bool)
    (decider : InPSPACE pointLanguage) (writer : PolyTime (compile r s)) :
    InPSPACE (Occurrence.Affine.onWord r s) :=
  of_reduction decider ⟨compile r s,writer,fun w => (compile_ok r s w).symm⟩

#print axioms membership_of_machines
end FiniteDrawing.Compile
