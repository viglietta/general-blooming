import GateInput
import GateNet
import GateSphere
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

theorem degreeTest {p : X → Point} (h : FileRead s f) (b : Spot s p) :
    Count s (fun x => degree (solid (f x)) (p x)) := by
  apply amount (rows h)
  intro Y t v k c d
  exact has (folded (fileLift h v c) d) (b.lift v c)

theorem limitsTest (m : Model) (h : FileRead s f) (a : Index s i) :
    Flag s (fun x => limits m (solid (f x)) (i x)) := by
  have d := folded h a
  have e := d.card sameSpot
  cases m with
  | general => exact Flag.yes _
  | triangular => exact Flag.eq e (Count.const _ 3)
  | bounded =>
    refine Flag.both ((Flag.lt (Count.const _ 12) e).neg.iff fun _ => not_lt) ?_
    apply d.all
    intro Y t v p w u
    have k := degreeTest (fileLift h v w) u
    exact (Flag.eq k (Count.const _ 3)).either (Flag.eq k (Count.const _ 4))

theorem rowsTest (m : Model) (h : FileRead s f) :
    Flag s (fun x => ∀ i, rowOK m (f x) i) := by
  apply every (rows h)
  intro Y t v i c a
  have k := fileLift h v c
  have r := slots k a
  exact (Flag.eq ((folded k a).card sameSpot) r).both
    ((Flag.eq ((target k a).card sameSpot) r).both
      (((paired k a).all (fun _ p => p.2.2.2 = 0) (fun _ _ _ b => b.2.level)).both
        (limitsTest m k a)))

#print axioms rowsTest
end ContinuousBlooming.Drawings.Integer.Gate
end
