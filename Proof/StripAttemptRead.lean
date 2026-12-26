import StripAttemptLower
import StripTopologyPhysical

noncomputable section
namespace PairedInteger.Strip.Topology.Assembly
open FreeNet.Distributed FreeNet.Distributed.Twelve
open FreeNet.Distributed.Twelve.ShellScale.Schedule (build)
open FreeNet.Distributed.Twelve.Hinge FreeNet.Distributed.Twelve.Hinge.Attempts
open SaddleMount.Strip.Source (explicit_scale sourceRadius)
open SaddleShell SaddleShell.DividerMotion SaddleShell.ActualFaces
open scoped Classical
set_option maxHeartbeats 750000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 100000
variable {n : ℕ} {I : SingleCut.Instance n} {ε M μ η δ u : ℝ}
    (A : Assembly I) (g : A.blueprint.Good μ η δ)
    (X : DividerTree.Slabs.Actual (build I).D.mount g.tree)

theorem realFront (i : Tile I) :
    X.polygon (X.layout.base false i) = (A.surface i).front := by
  rw [X.polygon_base]
  exact (plate_front (g.plate i)).trans (g.front i)

theorem realNet (i : Tile I) (P : Point) (h : P ∈ (A.surface i).front) :
    X.net (X.layout.base false i) P = DividerMotion.run 0 false 1 (A.blueprint.path i) P := by
  change P ∈ (A.blueprint.panel i).front at h
  rw [← g.front,← plate_front] at h
  obtain ⟨p,hp,rfl⟩ := (Plate.Face.front (A:=g.tree.plate i)).mem.mp h
  change X.net (X.name i .front) _ = _
  refine (X.read_net (i:=i) (p:=p) hp).trans ?_
  rw [Tree.Bridge.net,Tree.Bridge.releaseAt,
    Dock.fixed ((X.dock.height p).trans (Plate.Mark.front_height hp)),Tree.Bridge.coord,
    Homeomorph.symm_apply_apply,Tree.carry,p.stationary (.inl hp.1) 0]
  have hrear : p.rear = false := by
    simp [Plate.Mark.rear,Plate.Mark.front_height hp,(g.tree.plate i).thick.ne]
  rw [hrear,Blueprint.run_front]
  rfl


theorem held {P : Point} (p : P ∈ (A.surface (Scheme.root I)).front) :
    X.net (X.layout.base false (Scheme.root I)) P = P := by
  rw [A.realNet g X _ _ p]
  change run 0 false 1 (A.blueprint.path A.blueprint.hub) P = P
  rw [A.blueprint.root]
  rfl

def read {U : Type} [TopologicalSpace U] {s t : U} (h1 : g.tree.Safe 1)
    (W : X.data.Attempt s t) (clear : W.clear) :
    Sheets (build I) A.surface s t (fun p => (X.dock.frame p).2.1) where
  trace i := {
    f := W.move (X.layout.base false i)
    rigid := by rw [← A.realFront g X i]; exact W.rigid _
    cont := by rw [← A.realFront g X i]; exact W.cont _ }
  start i P p := W.start (X.layout.base false i) P (by rw [← A.realFront g X] at p;exact p)
  keeps i j e P pi pj t := (W.keeps _ _ (X.labels.front i j e) P
    (by rw [← A.realFront g X] at pi;exact pi)
    (by rw [← A.realFront g X] at pj;exact pj) t).symm
  root P p := (W.finish (X.layout.base false (Scheme.root I)) P
    (by rw [← A.realFront g X] at p;exact p)).trans (A.held g X p)
  clear := by
    intro t l k p hp q hq
    rw [← A.realFront g X] at hp hq
    exact clear t _ _ (by intro e; cases e) p hp q hq
  flat i P p := by
    rw [← A.realFront g X] at p
    change (X.dock.frame (W.move (X.layout.base false i) t P)).2.1 = 0
    rw [W.finish _ _ p]
    exact X.flat h1 p

end PairedInteger.Strip.Topology.Assembly
end
