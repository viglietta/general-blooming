import SolverSampleShellStrength
import SolverSmallMeasure
import SolverSmallJacket
import SolverSmallWorking

noncomputable section
namespace TriangleTree.SmallTest
open scoped Classical
open Complexity FreeNet.Distributed.Twelve.ShellScale.Code
open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open FiniteDrawing.Compile.Serial (Computes)
open SaddleShell (Point ContactPolicy Placement)
open Book Book.Jacket Book.Development Book.Development.Address Book.BridgeMotion
open Growth.Cover (Skin net)
open Bridge FiniteDrawing
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 4096
set_option maxHeartbeats 260000

open Book.Development (radius limit)
open Book.Jacket (Casing)
variable {X : Type} {s : X → Word} {n : X → ℕ} {I : ∀ x, SingleCut.Instance (n x)}
    {μ : X → ℝ}

private theorem point_radius {A : X → Type} [∀ x, Serial.Layout (A x)]
    [∀ x, SerialTag (A x)] [∀ x, Fintype (A x)]
    (l : Serial.Listed s A) (p : ∀ x, A x → Point) (a : OnSites s p) :
    ∃ R : X → ℝ, Scalar s R ∧ ∀ x, 0 < R x ∧
      ∀ i, Blade.Joint.Error.Close (p x i) (R x) := by
  let φ := fun x i => radius (p x i)
  have h := radius_read (X:=Sigma A) (s:=Computes.extend s (Serial.labels A))
    (p:=fun y => p y.1 y.2) a
  have b := Book.Attach.total_cost (E:=A) l φ h
  refine ⟨_,(Scalar.one s).add b,fun x => ?_⟩
  have z (i) (_ : i ∈ Finset.univ) : 0 ≤ φ x i := (limit (p x i)).nonneg
  refine ⟨add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg z),fun i => ?_⟩
  exact (limit (p x i)).widen ((Finset.single_le_sum z (Finset.mem_univ i)).trans
    (le_add_of_nonneg_left zero_le_one))

theorem jacket_extent (C : ∀ x, Casing (I x) (μ x))
    (h : Computes s (fun x => NCLWord.encode (I x))) (ord : ∀ x, Serial.Policy (I x))
    (a : OnSites s (fun x => (C x).position)) :
    ∃ R : X → ℝ, Scalar s R ∧ ∀ x, 0 < R x ∧ (C x).extent (R x) := by
  exact point_radius (site_list h ord) (fun x => (C x).position) a

#print axioms jacket_extent
end TriangleTree.SmallTest
