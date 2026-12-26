import StripSwingPlate
noncomputable section
namespace PairedInteger.Strip.Topology
open FreeNet.Distributed FreeNet.Distributed.Twelve
open FreeNet.Distributed.Twelve.ShellScale.Code FreeNet.Distributed.Twelve.ShellScale.Schedule
open FreeNet.Distributed.Twelve.Hinge
open SaddleMount.Strip.Source (explicit_scale wire sourceBits sourceRadius)
open SaddleShell SaddleShell.DividerMotion
open SaddleMount.Strip.Positive (Setup)
open ShellScale (tiny tiny_pos tiny_anti tiny_le_one)
open scoped Classical
set_option maxHeartbeats 520000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 100000
variable {m : ℕ} {J : SingleCut.Instance m} {j k : ℕ} {ε M : ℝ}

open SaddleMount.EffectivePlane (Plane residual lift)
open SaddleMount.ExplicitNormal (dot)
namespace Pattern.Coating
variable {P : Pattern J} (H : P.Coating k) {μ η δ : ℝ}
  (wd : width μ = rimWidth k) (dp : depth μ = (rimDepth k : ℝ))
  (g : P.assembly.blueprint.Good μ η δ)

open SaddleMount.Strip (world)
def zeroSlot (i : Tile J) : Fin (sideCount J i) := ⟨0,by have := (sizes J i).1; omega⟩

def rootPlane := H.base (Scheme.root J)
def bridgePlane := H.plane (Scheme.root J) (zeroSlot _)

def finish (r : Bool) (x : Vec) : Vec :=
  let y := Swing.inward H.rootPlane x
  if r then Swing.turnBack H.rootPlane H.bridgePlane (rimDepth k) y else y

theorem home (x : Vec) : world H.rootPlane (lift (Swing.inward H.rootPlane x)) = lift x :=
  Swing.into (H.unit _) _

variable (L : P.assembly.blueprint.Landing η)
include wd dp
theorem line :
    let R := P.assembly.blueprint
    let D := H.regular R.hub R.spare R.bridge
    (g.bridge L).line = SaddleMount.Strip.side (rimDepth k) (H.unit _) D.1 D.2.1 D.2.2 :=
  H.side_eq wd dp _ _ P.assembly.blueprint.bridge

theorem docked (r : Bool) (x : Vec) :
    let D := g.bridge L
    D.frame (world H.rootPlane (lift (H.finish r x))) =
      Paired.land D.line.shift (depth μ) r (D.frame (lift x)) := by
  intro D
  let R := P.assembly.blueprint
  let y := Swing.inward H.rootPlane x
  have f (p : Point) : D.frame (world H.rootPlane p) = bridgeCoordinates D.line p := by
    rw [rootPlane,←H.frame]
    exact D.root p
  rw [show D.frame (lift x) = bridgeCoordinates D.line (lift y) from
    (congrArg D.frame (H.home x).symm).trans (f _),f]
  cases r
  · rfl
  change bridgeCoordinates D.line (lift (Swing.turnBack H.rootPlane H.bridgePlane (rimDepth k) y)) = _
  have b : H.bridgePlane = H.cut R.hub R.spare := by
    unfold bridgePlane cut
    exact congrArg (H.plane _) (Fin.ext P.assembly.root_index.symm)
  rw [b,H.line wd dp g L,dp]
  have u := H.regular R.hub R.spare R.bridge
  have z := g.thick
  rw [dp] at z
  erw [Swing.returned (H.unit R.hub) u.1 u.2.1 u.2.2 z,Swing.flattened]

#print axioms docked
end Pattern.Coating
end PairedInteger.Strip.Topology
end
