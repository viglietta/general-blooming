import GateRows
noncomputable section
namespace ContinuousBlooming.Drawings.Integer.Gate
open SaddleShell FiniteDrawing
open scoped Classical
set_option maxHeartbeats 500000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 100000
open Complexity
open Bridge.Emit (ones)
open FreeNet.Distributed.Twelve.ShellScale.Code (Flag Count)
open FiniteDrawing.Compile.Serial (Computes)
open Triangles (solid)
variable {X Y : Type} {s : X → Word} {t : Y → Word} {n : X → ℕ}

variable {f : X → File}

variable {i j : ∀ x, Faces (f x)}

variable {F G : X → Finset Point} {p : X → Point}

theorem has (a : Bag s Spot F) (b : Spot s p) : Flag s (fun x => p x ∈ F x) :=
  (a.ex (fun x q => q = p x) (fun v _ c r => sameSpot r (b.lift v c))).iff fun _ => by simp

theorem hasPair {U : X → Finset (Point × Point)} {u : X → Point × Point}
    (a : Bag s PairedSpot U) (b : PairedSpot s u) : Flag s (fun x => u x ∈ U x) :=
  (a.ex (fun x q => q = u x) (fun v _ c r => samePair r (b.lift v c))).iff fun _ => by simp

theorem overlap (a : Bag s Spot F) (b : Bag s Spot G) :
    Count s (fun x => (F x ∩ G x).card) := by
  apply (a.count sameSpot (fun x p => p ∈ G x)
    (fun v p c r => has (b.lift v c) r)).change
  intro x
  simp only [Finset.filter_mem_eq_inter]

theorem touching {i j : ∀ x, Fin (n x)} (a : Index s i) (b : Index s j)
    (u : Bag s Spot F) (w : Bag s Spot G) :
    Flag s (fun x => i x ≠ j x ∧ 2 ≤ (F x ∩ G x).card) :=
  (indices a b).neg.both ((Flag.lt (overlap u w) (Count.const s 2)).neg.iff
    fun _ => not_lt)

theorem hingeTest (h : FileRead s f) (a : Index s i) (b : Index s j) :
    Flag s (fun x => hinge (solid (f x)) (i x) (j x)) :=
  touching a b (target h a) (target h b)

theorem jointTest (h : FileRead s f) (a : Index s i) (b : Index s j) :
    Flag s (fun x => joint (solid (f x)) (i x) (j x)) :=
  touching a b (folded h a) (folded h b)

theorem heldTest {z : X → Point × Point} (h : FileRead s f) (r : PairedSpot s z)
    (a : Index s i) (b : Index s j) :
    Flag s (fun x => held (solid (f x)) (z x) (i x) (j x)) :=
  (hingeTest h a b).both ((hasPair (paired h a) r).both (hasPair (paired h b) r))

theorem fileLift (h : FileRead s f) (v : Y → X) (a : Computes t (fun y => s (v y))) :
    FileRead t (fun y => f (v y)) := h.lift v a

theorem indexLift {i : ∀ x, Fin (n x)} (b : Index s i) (v : Y → X)
    (a : Computes t (fun y => s (v y))) : Index t (fun y => i (v y)) := b.lift v a

end ContinuousBlooming.Drawings.Integer.Gate
end
