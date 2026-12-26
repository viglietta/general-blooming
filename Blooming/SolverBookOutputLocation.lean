import SolverBookLaunch
import SolverBookAssigned
import SolverWingCarry
import SolverBookOutputLabels

noncomputable section
namespace TriangleTree.Book.Output
open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open FreeNet.Distributed.Twelve.ShellScale.Code
open Complexity Bridge
open FiniteDrawing.Compile.Serial (Computes)
open Comparisons Comparisons.Wing FanSample Attach Balance.Zigzag
open Serial (Listed Layout labels code)
open scoped Classical
set_option maxHeartbeats 185000
set_option synthInstance.maxSize 512
variable {Ω : Type} {s : Ω → Word} {n : Ω → ℕ} {I : ∀ x, SingleCut.Instance (n x)}
    (h : Computes s (fun x => NCLWord.encode (I x))) (ord : ∀ x, Serial.Policy (I x))

open Clear (Key ambient first finish)
open Crossing (transport)
section
variable {k : ℕ} {J : SingleCut.Instance k} {r : ℝ}
    (S : Space r (Fintype.card (A J))) (T : Space r (Fintype.card (B J)))

def component (J : SingleCut.Instance k) : Body J → Key J
  | .inl (.inl i) => .inl (some i.1)
  | .inl (.inr j) => .inr (some j.1)
  | .inr (.inl false) | .inr (.inr (.inl _)) => .inl none
  | .inr (.inl true) | .inr (.inr (.inr _)) => .inr none

def initial (t : ℝ) (f : Body J → Face) (i : Body J) :=
  transport (ambient S T (Front.dial r (home J)) (first S T t) (component J i)) (f i)

def target (f : Body J → Face) (i : Body J) :=
  transport (ambient S T (finish S T) Real.pi (component J i)) (f i)
end

end TriangleTree.Book.Output
