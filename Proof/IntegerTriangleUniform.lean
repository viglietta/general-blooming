import IntegerTriangleEndpoint
import SolverFanBridgeMotion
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
open Book.Jacket.Repaired
open Blade.Joint (Corner)
open Comparisons Comparisons.Wing
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 4096
set_option maxHeartbeats 360000
open Book.Jacket.Grid

variable {X : Type} {s : X → Word} {n : X → ℕ} {I : ∀ x, SingleCut.Instance (n x)}
    (h : Computes s (fun x => NCLWord.encode (I x))) (ord : ∀ x, Serial.Policy (I x))

include h ord

theorem charted_motion :
    ∃ μ ε, Scalar s μ ∧ Scalar s ε ∧
      ∃ f : ∀ x, (charted (I x)).model.Fits (μ x),
        OnSites s (fun x => (selectedCase (I x) (f x)).position) ∧
        ∀ x, (selectedCase (I x) (f x)).Closed ∧ 0 < ε x ∧
          Retains (selectedCase (I x) (f x)) (ε x) := by
  let B := fun x => charted (I x)
  have p := charted_production h ord
  obtain ⟨_,w,u⟩ := SweepTest.free_scale h ord B p.radius p.color
    p.inventory p.swing p.phase.cos p.sealed p.fine p.low
  obtain ⟨μ,z,f,y⟩ := Production.fit h B p w u
  obtain ⟨ε,r,v⟩ := charted_budget h ord z f y
  exact ⟨μ,ε,z,r,f,p.template.position h z f,fun x =>
    ⟨(y x).2.1,(v x).1,(v x).2 _ (v x).1 le_rfl⟩⟩

theorem charted_endpoints :
    ∃ μ ε, Scalar s μ ∧ Scalar s ε ∧
      ∃ f : ∀ x, (charted (I x)).model.Fits (μ x),
        OnSites s (fun x => (selectedCase (I x) (f x)).position) ∧
        ∀ x, (selectedCase (I x) (f x)).Closed ∧ 0 < ε x ∧
          ∀ q : Casing.Site (I x) → Point, Deform.General q →
          (∀ i, dist (q i) ((selectedCase (I x) (f x)).position i) ≤ ε x) →
          ∃ b : Reader.Rows (disk (I x)) (q ∘ Casing.sew (I x)) (triangles (I x) q),
            let F := Output.data (triangles (I x) q) (Address.terminal b.linkage (triangles (I x) q))
            Repaired.spaced b ∧ Drawing.Endpoints F ∧
              ((I x).canReverse → ∀ rule keep, ExplicitFile.feasible F rule keep) := by
  obtain ⟨μ,ε,z,r,f,v,a⟩ := charted_motion h ord
  exact ⟨μ,ε,z,r,f,v,fun x =>
    ⟨(a x).1,(a x).2.1,fun _ g l => retained_endpoints (a x).2.2 g l⟩⟩

#print axioms charted_motion
#print axioms charted_endpoints
end TriangleTree.SmallTest
end
