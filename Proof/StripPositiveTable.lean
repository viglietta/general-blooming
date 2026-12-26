import StripPositiveEnds
import StripSocketMap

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

def walls (J : SingleCut.Instance m) (j : ℕ) (i : Tile J) (k : Fin (sideCount J i)) :=
  sidePlane J j i k.val

theorem vertex_read (J : SingleCut.Instance m) (j : ℕ) (i : Tile J) (k : Fin (sideCount J i)) :
    triplePoint (foldedPlane J j i) (walls J j i) k = vertexPoint J j i k.val := by
  rw [triplePoint,vertexPoint,walls,walls,back_eq,prevId]
  by_cases h : k.val = 0
  · rw [h,ite_eq_left rfl,ite_eq_right (by decide : ¬0<0)]
  rw [ite_eq_right h,ite_eq_left (by omega : 0<k.val)]

theorem hub_raw (J : SingleCut.Instance m) : rimRaw J (Scheme.root J) 0 = Socket.hubRaw J := by
  have b := (sizes J (Scheme.root J)).1
  have h : nextId (sideCount J (Scheme.root J)) 0 = 1 := by
    rw [nextId,ite_eq_left (by omega)]
  have u : nextId (sideCount J (Scheme.root J)) 1 = 2 := by
    rw [nextId,ite_eq_left (by omega)]
  simp only [rimRaw,h,u]
  rfl

theorem hub_wall (f : Level J l j) :
    sidePlane J j (Scheme.root J) 0 = hubSide J j := by
  rw [free_read j (bridge J)]
  change band J j none (rimRaw J (Scheme.root J) 0) = _
  have h : march J j none = [] := by
    simp [march,Socket.depth,Socket.route,SaddleMount.Strip.Source.hinges]
  rw [hub_raw,band,h,carryPlanes,localBand,offsetSide,Socket.intervalSide,
    Socket.head_at_root,Socket.depth,Socket.shift,sub_self,add_zero]
  have u := (Socket.hub_near J j f.room.digits).1.unit
  change makeSide _ _ (hubPin J j) = _
  rw [makeSide,hubSide,fresh,axial,lateral,normFactor,u,mul_one]

theorem plate_unit (J : SingleCut.Instance m) (j : ℕ) (i : Tile J) :
    dot (foldedPlane J j i).1 (foldedPlane J j i).1 = 1 := by
  rcases i with t|b
  · exact stand_unit J j t
  change dot (plate J j b).1 (plate J j b).1 = 1
  rw [plate,SaddleMount.Strip.Source.carry_dot]
  exact (Socket.near J b j).2.unit

structure Table (J : SingleCut.Instance m) (j l : ℕ) : Prop where
  level : Level J l j
  transverse : ∀ i (k : Fin (sideCount J i)), det (foldedPlane J j i)
    (sidePlane J j i (prevId (sideCount J i) k.val)) (sidePlane J j i k.val) ≠ 0
  strict : ∀ i (k v : Fin (sideCount J i)), v ≠ k → v ≠ back k →
    residual (sidePlane J j i v.val) (lift (vertexPoint J j i k.val)) < 0
  error : ∀ i (k : Fin (sideCount J i)),
    err (lift (vertexPoint J j i k.val)) (lift (label J i k.val)) ≤ tiny (errorBits J l)^2
  weld : ∀ i q, ∀ h : (build J).link i q, Welds (foldedPlane J j i) (foldedPlane J j q)
    (walls J j i) (walls J j q) (outer J i q h) (inner J i q h)
  seed : ∀ i (v : Fin (sideCount J i)), Free J i v.val →
    (∀ q, ∀ h : (build J).link q i, ¬ Touch (inner J q i h) v) →
    ∃ n : Plane, dot n.1 n.1 = 1 ∧ dot n.1 (foldedPlane J j i).1 = 0 ∧
      sidePlane J j i v.val = fresh (parameter (accuracy J j)) (foldedPlane J j i) n

#print axioms hub_wall
end PairedInteger.Strip.Topology
end
