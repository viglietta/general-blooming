import StripPositiveTable
import StripPositiveDrift

noncomputable section
namespace PairedInteger.Strip.Topology
open FreeNet.Distributed FreeNet.Distributed.Twelve
open FreeNet.Distributed.Twelve.ShellScale.Schedule (build)
open SaddleMount.Strip.Source (explicit_scale wire sourceRadius)
open SaddleMount.Strip.Positive
open SaddleMount.EffectivePlane (Plane residual)
open SaddleMount.Strip (world world_front)
open SaddleMount.ExplicitNormal (dot)
open SaddleShell (Point Placement)
open SaddleShell.DividerMotion (Original Initial Joint)
open SaddleKin (V Frame)
open Socket (oldDock oldFrame oldAngle incline stand_unit supportAngle stand_angle
  centerBits center_fit dock_bound hubSide hubPin HingeAt DockAt)
open ShellScale (tiny tiny_pos tiny_anti tiny_le_one)
open scoped Classical
set_option maxHeartbeats 420000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 100000
variable {m : ℕ} {J : SingleCut.Instance m} {j : ℕ} {ε M : ℝ}
open SaddleMount.EffectivePlane (lift det meet err)
open SaddleMount.Strip (Weld placement parameter fresh value)
open SaddleMount.Strip.Source (makeSide normFactor axial lateral tangentPlane carryPlanes)
open Measured (errorBits)
variable {l : ℕ}

namespace Table
variable (T : Table J j l)

include T in
theorem contour (i : Tile J) : Contour (foldedPlane J j i) (walls J j i) := by
  refine ⟨(sizes J i).1,plate_unit J j i,?_,?_⟩
  · intro k
    have e : (back k).val = prevId (sideCount J i) k.val := by
      rw [back_eq,prevId]
      split_ifs <;> omega
    rw [walls,walls,e]
    exact T.transverse i k
  intro k v h w
  rw [vertex_read]
  exact T.strict i k v h w

theorem outer_plane {i q : Tile J} (h : (build J).link i q) :
    walls J j i (outer J i q h) = foldedPlane J j q := (paired_read j h).1

theorem inner_plane {i q : Tile J} (h : (build J).link i q) :
    walls J j q (inner J i q h) = foldedPlane J j i := (paired_read j h).2

def folded : Folded J j (tiny (errorBits J l)) where
  rim i := (T.contour i).cycle
  frame i := placement (T.contour i).unit
  map _ := rfl
  inside i q h := by
    rw [←outer_plane h]
    exact (T.contour _).supported _
  outside i q h := by
    rw [←inner_plane h]
    exact (T.contour _).supported _
  ends i q h := (T.contour i).pair (T.contour q) (outer_plane h) (inner_plane h) (T.weld i q h)
  dock := by
    rw [←hub_wall T.level]
    exact (T.contour _).supported (hubIndex J)
  near i k := by
    rw [(T.contour i).at_vertex,vertex_read]
    have e := T.error i k
    rw [←Socket.movement] at e
    exact (sq_le_sq₀ (sep_nonneg _ _) (tiny_pos _).le).mp e

def panelSet := T.folded.pattern (T.folded.make T.level)

def coating : T.panelSet.Coating (accuracy J j) where
  base := foldedPlane J j
  unit := plate_unit J j
  frame := T.folded.map
  plane := walls J j
  supports i k _ := (T.contour i).supported k
  seed := T.seed
  crossing i q h _ _ u v _ := (T.contour i).crossing (T.contour q)
    (outer_plane h) (inner_plane h) (T.weld i q h) u v

theorem label_at (i : Tile J) (k : Fin (sideCount J i)) :
    (T.panelSet.rim i).spatial (T.panelSet.frame i) k = lift (vertexPoint J j i k.val) :=
  ((T.contour i).at_vertex k).trans (congrArg lift (vertex_read J j i k))

theorem based (i : Tile J) : T.coating.base i = foldedPlane J j i := rfl
theorem wall_at (i : Tile J) (k : Fin (sideCount J i)) :
    T.coating.plane i k = sidePlane J j i k.val := rfl

#print axioms folded
#print axioms coating
end Table
end PairedInteger.Strip.Topology
end
