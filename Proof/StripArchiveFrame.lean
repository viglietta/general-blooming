import StripArchiveTransfer
import IntegerTriangleFrameMesh
noncomputable section
namespace PairedInteger.Strip.Topology
open FreeNet.Distributed FreeNet.Distributed.Twelve
open FreeNet.Distributed.Twelve.ShellScale.Code FreeNet.Distributed.Twelve.ShellScale.Schedule
open SaddleShell SaddleShell.DividerMotion SaddleShell.ActualFaces
open FiniteDrawing
open scoped Classical
set_option maxHeartbeats 650000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 100000
variable {m : ℕ} {J : SingleCut.Instance m} {μ t : ℝ}
  {T : Tree (Tile J) μ t}

open TriangleTree.Book.Jacket.Repaired (Frame)
open SaddleMount.EffectivePlane (lift)

def readFrame (E : Placement) : Frame where
  f := E.coordinates
  k := 1
  pos := zero_lt_one
  sq p q := (E.readout_rigid p q).trans (one_mul _).symm
  blend := by
    intro a b e p q
    rw [show a = 1-b by linarith only [e]]
    exact TriangleTree.Book.Jacket.affine_of_rigid E.readout_rigid p q b

namespace Pattern.Coating
variable {P : Pattern J} {k : ℕ} (H : P.Coating k) {η δ : ℝ}
  (wd : width μ = rimWidth k) (dp : depth μ = (rimDepth k : ℝ))
  (g : P.assembly.blueprint.Good μ η δ) (L : P.assembly.blueprint.Landing η)
  {i : Tile J} {f : (g.plate i).Face}

def view := readFrame (P.frame (Scheme.root J))
def scaleView := (view (P:=P)).enlarged H.file

theorem locate {x : Vec} {y : Point} (e : SaddleMount.Strip.world H.rootPlane (lift x) = y) :
    lift x = (view (P:=P)).f y := by
  rw [rootPlane,← H.frame] at e
  rw [←e]
  exact ((P.frame (Scheme.root J)).readout_f _).symm

def unpack (M : ExplicitFile.Mesh) (p : ExplicitFile.Entry) :=
  (ExplicitFile.realVec (ExplicitFile.common M) p.1,ExplicitFile.realVec (ExplicitFile.common M) p.2)

include wd dp in
theorem key (q : Paired.Key f) :
    let C := q.material (g.corners i)
    unpack H.file (H.entry g q) =
      H.scaleView.pair (C.openAt 1,(g.bridge L).net C) := by
  obtain ⟨u,v⟩ := H.paired wd dp g L q
  exact Prod.ext (Frame.entry _ (H.locate u)) (Frame.entry _ (H.locate v))

#print axioms key
end Pattern.Coating
end PairedInteger.Strip.Topology
end
