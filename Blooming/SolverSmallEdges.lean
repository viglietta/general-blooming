import SolverSmallBounds
import SolverSmallScales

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

open SaddleShell (Point)
open SaddleKin (point)
open Book.Development
open Book.Attach (PageData)
open Blade.Joint (Corner)
open Blade.Joint.Error (Close)
variable {p : X → Point} {f : X → Face}
set_option synthInstance.maxSize 512

variable {g : ∀ x, A x → Face}

theorem lower_edges (L : Listed s A)
    (h : PageData (Computes.extend s (labels A)) (fun y => g y.1 y.2))
    (z : ∀ x i, 0 < Book.Spine.size (g x i)) :
    ∃ t, Scalar s t ∧ ∀ x, 0 < t x ∧
      ∀ i (c d : Corner), c ≠ d → t x ≤ radius (c.get (g x i) - d.get (g x i)) := by
  let : Fintype Corner := ⟨{.apex,.lo,.hi},by rintro (_|_|_) <;> simp⟩
  let P := fun (v : Corner × Corner) x t =>
    v.1 ≠ v.2 → ∀ i, t ≤ radius (v.1.get (g x i) - v.2.get (g x i))
  have f (v : Corner × Corner) : ∃ t, Scalar s t ∧ ∀ x, 0 < t x ∧ P v x (t x) := by
    by_cases a : v.1 = v.2
    · exact ⟨_,Scalar.one s,fun _ => ⟨one_pos,fun e => (e a).elim⟩⟩
    obtain ⟨t,r,k⟩ := lower_edge (g:=g) L h z v.1 v.2 a
    exact ⟨t,r,fun x => ⟨(k x).1,fun _ i => ((k x).2 i).le⟩⟩
  obtain ⟨t,u,y⟩ := finiteScales (P:=P) univ
    (fun _ _ _ _ _ k m a i => k.trans (m a i)) f
  exact ⟨t,u,fun x => ⟨(y x).1,fun i c d a => (y x).2 (c,d) (mem_univ _) a i⟩⟩

#print axioms lower_edges

end TriangleTree.SmallTest
