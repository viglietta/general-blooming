import SolverAssembleNumbered
import SolverAssembleRows

noncomputable section
namespace FreeNet.Distributed.Twelve.ShellScale.Code.Paired
open Complexity ConvexUnfolding SaddleShell SaddleShell.DividerMotion
open FiniteDrawing.Compile.Serial (Computes)
open SectionF.RegisteredListFold (encodeList)
open scoped Classical
set_option maxHeartbeats 500000
set_option synthInstance.maxSize 512
namespace Enumeration

variable {Z : Layout}
abbrev Plan (Z : Layout) := ∀ x, Numbers (model Z x)
variable (N : Plan Z)

def labels (i : SourceInput) : Faces Z i → Word := (N i).row
def corner (y : Sigma (Faces Z)) : Keys Z y → Word := (N y.1).word y.2
def ticket := Computes.extend (Computes.extend source (labels N)) (corner N)

abbrev orig (z : Samples Z) := z.1.1
abbrev tile (z : Samples Z) := z.1.2.1
abbrev slot (z : Samples Z) := z.2.edge

theorem input : Computes (ticket N) (fun z => source (orig z)) :=
  (Computes.outer source (labels N)).weaken (corner N)

theorem tile_code : Computes (ticket N) (fun z => Serial.code (tile z)) := by
  have h : Computes (Computes.extend source (labels N))
      (fun y => pairWords (Serial.code y.2.1)
        (encodeList (((N y.1).entries y.2).map ((N y.1).word y.2)))) :=
    Computes.inner source (labels N)
  exact h.fst.weaken (corner N)

theorem symbol : Computes (ticket N) (fun z =>
    token (((N (orig z)).e (tile z)).symm (slot z)).val z.2.along z.2.high z.2.swinging) :=
  Computes.inner _ (corner N)

theorem number : Count (ticket N) (fun z =>
    (((N (orig z)).e (tile z)).symm (slot z)).val) := by
  have h := symbol N
  unfold token at h
  exact h.fst

theorem flags :
    Computes (ticket N) (fun z => [z.2.along]) ∧
    Computes (ticket N) (fun z => [z.2.high]) ∧
    Computes (ticket N) (fun z => [z.2.swinging]) := by
  have h := symbol N
  unfold token at h
  exact ⟨h.snd.fst,h.snd.snd.fst,h.snd.snd.snd⟩

theorem words :
    Computes (Computes.extend source (labels N))
      (fun y => encodeList (((N y.1).entries y.2).map (corner N y))) := by
  have h : Computes (Computes.extend source (labels N))
      (fun y => pairWords (Serial.code y.2.1)
        (encodeList (((N y.1).entries y.2).map (corner N y)))) :=
    Computes.inner source (labels N)
  exact h.snd

#print axioms number
#print axioms flags
#print axioms words
end Enumeration
end FreeNet.Distributed.Twelve.ShellScale.Code.Paired
