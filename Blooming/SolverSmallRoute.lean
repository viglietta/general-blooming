import SolverSmallRows
import SolverBookBridgeFinal

noncomputable section
namespace TriangleTree.SmallTest
open Finset Bridge.Workspace Bridge.Workspace.Triangular.BoxCut
open FiniteDrawing.FiniteZero.Thom
open scoped Classical
set_option maxHeartbeats 200000

open Complexity FreeNet.Distributed.Twelve.ShellScale.Code
variable {X : Type} {s : X → Word}
open Set Filter Topology
open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open FiniteDrawing.Compile.Serial (Computes)
open Serial (Layout Listed list labels)
variable {A : X → Type} [∀ x, Layout (A x)] [∀ x, SerialTag (A x)]

open SaddleShell (Point ContactPolicy Placement)
open Book Book.Jacket Book.Development Book.Development.Address Book.BridgeMotion
open Growth.Cover (Skin net)
open Bridge FiniteDrawing
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 4096
variable {n : ℕ} {I : SingleCut.Instance n} {μ : ℝ}
    {C : Casing I μ} {M c d : ℝ}

structure Route (C : Casing I μ) (M c d : ℝ) where
  S : ℝ
  thickness : ℝ
  Q : Skin I → ℝ → Placement
  schedule : Schedule (net I) (C.position ∘ Casing.sew I) Q S thickness d
  early : I.canReverse → ∀ u ∈ Set.Ioc (0:ℝ) 1,
    Nonempty (Early (net I) (C.position ∘ Casing.sew I) (fun i => Q i u) M c u)
  middle : I.canReverse → ∀ u ∈ Set.Ioc (1:ℝ) 2,
    Distinct (net I) (chart I).home (C.position ∘ Casing.sew I) Q u d

variable {q : Casing.Site I → Point} {f : Skin I → Face}
    (b : Reader.Rows (chart I) (q ∘ Casing.sew I) f)

def clean :=
  ∃ η > 0, Deform.Gap (Set.range (net I).corners) (landing b) η

theorem route_correct (a : C.Closed) (R : Route C M c d)
    {A D B δ v : ℝ}
    (z : Budget (net I) (C.position ∘ Casing.sew I) (q ∘ Casing.sew I) C.surface A D B δ d)
    (r : Budget.Robust (net I) (C.position ∘ Casing.sew I) (q ∘ Casing.sew I) A D B δ M c v)
    (back : ∀ rule, Motion (Output.data f (Book.Development.Address.terminal b.linkage f)) rule → I.canReverse) :
    clean b ∧ ∀ rule keep,
      ExplicitFile.feasible (Output.data f (Book.Development.Address.terminal b.linkage f)) rule keep ↔ I.canReverse := by
  have u := nominal C a
  refine ⟨R.schedule.endpoint u b z,fun rule keep => ⟨?_,?_⟩⟩
  · exact fun ⟨w,_⟩ => back rule w
  intro e
  exact R.schedule.bloom u b z r (R.early e) (R.middle e) rule keep

#print axioms route_correct

end TriangleTree.SmallTest
