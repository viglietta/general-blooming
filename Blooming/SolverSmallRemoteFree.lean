import SolverSmallArcFree
import SolverSmallArcPanels
import SolverSmallArcShelf

noncomputable section
namespace TriangleTree.SmallTest
open Finset Bridge.Workspace Bridge.Workspace.Triangular.BoxCut
open FiniteDrawing.FiniteZero.Thom
open scoped Classical
set_option maxHeartbeats 200000

namespace SweepTest
open SaddleShell (Point)

open Complexity FreeNet.Distributed.Twelve.ShellScale.Code
open SaddleKin (V)
open Book.Attach.Backbone (direction)
variable {X : Type} {s : X → Word}
set_option synthInstance.maxSize 512

open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open FiniteDrawing.Compile.Serial (Computes)
open Serial (Layout Listed labels)

open SaddleShell (Placement)
open Book.Jacket (FrameData)

open SaddleKin (Side)
open TriangleTree.Blade.Joint (Corner)
open FanSample
open Book.Clear.Windows (Limits Phase)

open SaddleKin (point)
open Comparisons Comparisons.Wing
open Book.Attach (footL footR)
open Book.Clear (leftAt rightAt stopL stopR rowRate colRate opened)
open Book.Output (RowFan ColFan)
open Book.Jacket.Grid (Source)
open Set
set_option maxRecDepth 4096
set_option maxHeartbeats 340000

open Bridge
open Book.Clear.Writer (row col leftFoot rightFoot rowEnd)
variable {n : X → ℕ} {I : ∀ x, SingleCut.Instance (n x)} {r δ : X → ℝ}
    (h : Computes s (fun x => NCLWord.encode (I x))) (ord : ∀ x, Serial.Policy (I x))
    (M : ∀ x, Source (I x) (r x) (δ x))
    (a : Scalar s r) (c : Scalar s δ)
    (p : Book.Output.Inventory s I (fun x => (M x).file))
    (z : FrameData s (fun x => (M x).swing)) (k : Scalar s (fun x => Real.cos (M x).φ))

include h ord a c p z k

theorem stock :
    ∃ w : X → ℝ, Scalar s w ∧ ∀ x, 0 < w x ∧
      ∃ F, Blades (M x) F ∧ Boards (M x) F ∧ GapOn F (w x) := by
  let : Fintype Corner := ⟨{.apex,.lo,.hi},by rintro (_|_|_) <;> simp⟩
  obtain ⟨F,e,q⟩ := (blades_available h ord M a c p z k).pair
    (boards_available h ord M a p z k)
  obtain ⟨w,o,l⟩ := e.common
  refine ⟨w,o,fun x => ⟨(l x).1,F x,?_⟩⟩
  obtain ⟨f,g⟩ := q x (F x) (fun _ u => u)
  exact ⟨f,g,(l x).2⟩

theorem free_scale (g : ∀ x, (M x).Sealed) (y : ∀ x, Book.Clear.Fine (r x) (M x).φ)
    (lo : ∀ x, (r x)^2 ≤ δ x) :
    ∃ w : X → ℝ, Scalar s w ∧ ∀ x, 0 < w x ∧ ∀ μ, 0 < μ → μ ≤ w x → (M x).Free μ := by
  obtain ⟨w,u,b⟩ := stock h ord M a c p z k
  have e := min_read ((a.pow 47).div (Scalar.numeral s 2)) u
  refine ⟨_,min_read (Scalar.one s) (e.div (Scalar.numeral s 400)),?_⟩
  intro x
  obtain ⟨t,F,m,f,j⟩ := b x
  have R := (M x).S.pos
  exact ⟨lt_min one_pos (div_pos (lt_min (by positivity) t) (by norm_num)),
    fun _ μ l => paid (g x) m f j (y x) (lo x) μ l⟩

#print axioms stock
#print axioms free_scale
end SweepTest

end TriangleTree.SmallTest
