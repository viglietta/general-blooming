import StripSwingKey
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

open Paired (Key bit)
variable {i : Tile J} {f : (g.plate i).Face}

open SaddleMount.Strip (world)
def initialAt (i : Tile J) (e v : Fin (sideCount J i)) (s b : Bool) :=
  let x := H.pointAt i v (layer b)
  if s then Swing.slide (H.base i) (H.plane i e) (rimDepth k) (layer b) x else x

def emit (i : Tile J) (e v : Fin (sideCount J i)) (s b : Bool) : Vec × Vec :=
  let r := !s && b
  (Swing.inward H.rootPlane (H.pointAt i v (layer b)),
    H.finish r (SaddleMount.Develop.applyPath (H.route r i) (H.initialAt i e v s b)))

def entry (q : Key f) := H.emit i (P.index i q.edge) (number g q) q.swinging q.high

theorem free_of_swing (q : Key f) (h : q.swinging = true) :
    P.assembly.blueprint.hinge i q.edge = none := by
  cases q with
  | front e => contradiction
  | back e => contradiction
  | strip e u b z => exact (g.positive i e).mp u

include wd dp
theorem opening (q : Key f) :
    lift (H.initialAt i (P.index i q.edge) (number g q) q.swinging q.high) =
      (q.material (g.corners i)).openAt 0 := by
  rw [Plate.Mark.openAt,Key.local_open,initialAt]
  by_cases e : q.swinging = true
  · rw [ite_eq_left e,ite_eq_left e]
    exact H.swung wd dp i q.edge (free_of_swing g q e)
      g.thick (H.at_key wd dp g q) (layer_eq q.high).symm
  rw [ite_eq_right e,ite_eq_right e]
  exact H.at_key wd dp g q

theorem paired (L : P.assembly.blueprint.Landing η) (q : Key f) :
    let p := q.material (g.corners i)
    world H.rootPlane (lift (H.entry g q).1) = p.openAt 1 ∧
    world H.rootPlane (lift (H.entry g q).2) = (g.bridge L).net p := by
  intro p
  refine ⟨(H.home _).trans (H.first_key wd dp g q),?_⟩
  erw [Paired.net_position (i:=i) (g.bridge L) p (q.ordinary (g.corners i))]
  apply (g.bridge L).frame.injective
  rw [Homeomorph.apply_symm_apply]
  dsimp only [entry,emit]
  rw [H.docked wd dp g L,H.unfold_route wd dp g,H.opening wd dp g]
  unfold Tree.carry p
  erw [q.rear_flag (g.corners i)] <;> rfl

#print axioms paired
end Pattern.Coating
end PairedInteger.Strip.Topology
end
