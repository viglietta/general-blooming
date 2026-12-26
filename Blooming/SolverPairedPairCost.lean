import SolverPairedCut
import SolverShellShiftTileCode

noncomputable section
namespace FreeNet.Distributed.Twelve.ShellScale.Code.Paired.PairCost
open Complexity Bridge
open FiniteDrawing.Compile.Serial (Computes)
set_option maxHeartbeats 450000
set_option synthInstance.maxSize 512

variable {Ω : Type} {s : Ω → Word} {A C : Ω → Type}
  [∀ x, Serial.Layout (A x)] [∀ x, Serial.Layout (C x)]

theorem bySum {v : ∀ x, A x ⊕ C x}
    (h : Computes s (fun x => Serial.code (v x))) (f : ∀ x, A x ⊕ C x → ℕ × ℕ)
    (a : PairCost (Computes.extend s (Serial.labels A)) (fun y => f y.1 (.inl y.2)))
    (b : PairCost (Computes.extend s (Serial.labels C)) (fun y => f y.1 (.inr y.2))) :
    PairCost s (fun x => f x (v x)) :=
  ⟨Serial.readSum (A:=A) (B:=C) (v:=v) h (fun x z => Emit.ones (f x z).1) a.one b.one,
   Serial.readSum (A:=A) (B:=C) (v:=v) h (fun x z => Emit.ones (f x z).2) a.two b.two⟩

theorem byBit {b : Ω → Bool} (h : Computes s (fun x => [b x]))
    (f : Ω → Bool → ℕ × ℕ) (v : ∀ d, PairCost s (fun x => f x d)) :
    PairCost s (fun x => f x (b x)) := by
  constructor
  · exact (h.choose (v true).one (v false).one).change fun x => by
      cases e : b x <;> simp [e,List.headD]
  · exact (h.choose (v true).two (v false).two).change fun x => by
      cases e : b x <;> simp [e,List.headD]

#print axioms bySum
#print axioms byBit
end FreeNet.Distributed.Twelve.ShellScale.Code.Paired.PairCost
