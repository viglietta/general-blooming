import IntegerTriangleReplacement
import IntegerTriangleClearance
import IntegerTriangleReader
import SolverSmallJacket
import SolverSampleShellStrength
noncomputable section
namespace TriangleTree.Book.Jacket.Repaired
open Set Relation Growth Growth.Cover Output Casing
open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open Comparisons Comparisons.Wing FanSample
open Clear.Order.Layout (Tile)
open Blade.Joint (Corner)
open SaddleShell SaddleMount.TrianglePair.Flip
open TriangleTree.Deform
open scoped Classical
set_option maxHeartbeats 390000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 100000
open SaddleMount.TrianglePair

variable {k : ℕ} (I : SingleCut.Instance k) {μ : ℝ} (C : Casing I μ)

theorem explicit_gap (a : C.Closed) {g M : ℝ} (hg : 0 < g)
    (d : Gap (Casing.complex I) C.position g) (world : C.extent M) :
    let t := g / Flip.drop (Fintype.card (Casing.Site I))
       (Fintype.card (Changed I)) (Flip.loss g M)
    0 < t ∧ Gap (Repaired.complex I) C.position t := by
  let _ : Nonempty (Casing.Site I) := ⟨(false,lowID I)⟩
  apply (splits I).effective (diagonal_data I C a) d hg
  intro i
  simp only [Prod.norm_def,max_le_iff,Real.norm_eq_abs]
  exact (world i).coords

#print axioms explicit_gap
end TriangleTree.Book.Jacket.Repaired

namespace TriangleTree.SmallTest
open Complexity FreeNet.Distributed.Twelve.ShellScale.Code
open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open FiniteDrawing.Compile.Serial (Computes)
open SaddleShell (Point)
open SaddleKin (point)
open Blade.Joint (Corner)
open Growth.Cover (Skin)
open Book.Jacket Book.Development.Address Book.Output
open Bridge
open scoped Classical
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 4096

variable {X : Type} {s : X → Word} {n : X → ℕ} {I : ∀ x, SingleCut.Instance (n x)}
    (h : Computes s (fun x => NCLWord.encode (I x))) (ord : ∀ x, Serial.Policy (I x))

include h ord

theorem read_repaired {p : ∀ x, Casing.Site (I x) → Point}
    (a : VectorData (Book.Output.family s (fun x => Casing.Site (I x)))
      (fun y => point (p y.1 y.2))) :
    ReadPoints (A:=fun x => Skin (I x)) s (fun x i => p x ∘ Repaired.sewn (I x) i) := by
  intro c z
  let j := fun y : Sigma (fun x => Skin (I x)) =>
    (⟨y.1,Repaired.sewn (I y.1) y.2 c⟩ : Sigma (fun x => Casing.Site (I x)))
  exact (read_spatial (p:=fun y => p y.1 y.2) a z).lift j
    ((Computes.outer s (names I)).pair (repaired_site h ord c))

theorem repaired_gap {μ : X → ℝ} (C : ∀ x, Casing (I x) (μ x))
    (a : VectorData (Book.Output.family s (fun x => Casing.Site (I x)))
      (fun y => point ((C y.1).position y.2))) (b : ∀ x, (C x).Closed) :
    ∃ t : X → ℝ, Scalar s t ∧ ∀ x, 0 < t x ∧
      Deform.Gap (Repaired.complex (I x)) (C x).position (t x) := by
  let : Fintype Corner := ⟨{.apex,.lo,.hi},by rintro (_|_|_) <;> simp⟩
  exact effective (V:=fun x => Casing.Site (I x)) (p:=fun x => (C x).position)
    (f:=fun x => Repaired.sewn (I x)) (skin_list h ord) (read_repaired h ord a)
    (fun x => (Repaired.nominal (I x) (C x) (b x)).2)

#print axioms repaired_gap
end TriangleTree.SmallTest
end
