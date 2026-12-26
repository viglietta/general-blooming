import StripPositiveHubNear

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

def foldedPlane (J : SingleCut.Instance m) (j : ℕ) : Tile J → Plane :=
  Sum.elim (stand J j) (plate J j)

def hubIndex (J : SingleCut.Instance m) : Fin (sideCount J (Scheme.root J)) :=
  ⟨0,by have := (sizes J (Scheme.root J)).1;omega⟩

structure Folded (J : SingleCut.Instance m) (j : ℕ) (ε : ℝ) where
  rim : ∀ i, Cycle (sideCount J i)
  frame : Tile J → Placement
  map : ∀ i, (frame i).f = world (foldedPlane J j i)
  inside : ∀ i l, ∀ h : (build J).link i l,
    (rim i).Supported (frame i) (outer J i l h) (foldedPlane J j l)
  outside : ∀ i l, ∀ h : (build J).link i l,
    (rim l).Supported (frame l) (inner J i l h) (foldedPlane J j i)
  ends : ∀ i l, ∀ h : (build J).link i l,
    let p := (rim i).spatial (frame i)
    let q := (rim l).spatial (frame l)
    let k := outer J i l h
    let w := inner J i l h
    (p k = q w ∧ p (step k) = q (step w)) ∨ (p k = q (step w) ∧ p (step k) = q w)
  dock : (rim (Scheme.root J)).Supported (frame (Scheme.root J)) (hubIndex J) (hubSide J j)
  near : ∀ i k, close ε ((rim i).spatial (frame i) k) (reference J i k)

structure Room (J : SingleCut.Instance m) (j : ℕ) (ε M : ℝ) : Prop where
  digits : digitsNeeded J + 1 ≤ accuracy J j
  support : 1+2*2^digitsNeeded J ≤ M
  arm : 2*2^centerBits J ≤ M
  bound : ε ≤ 1
  slope : tiny j ≤ ε
  scale : 8*((1+M)*tiny (j+11)) ≤ ε

namespace Room
variable (h : Room J j ε M)
include h

theorem hub : len (oldDock J).origin ≤ M :=
  (dock_bound J).trans (by linarith only [h.support])

theorem blade (b : Blade J) : len (oldFrame J b).origin ≤ M :=
  (center_fit J b).trans h.arm

theorem fine : tiny (j+11) ≤ ε ∧ 16*tiny (j+11) ≤ ε ∧ 36*tiny (j+11) ≤ ε := by
  have z : tiny j = 2048*tiny (j+11) := by
    rw [tiny,tiny,pow_add]
    field_simp
    norm_num
  have e := h.slope
  rw [z] at e
  constructor
  · linarith only [e,tiny_pos (j+11)]
  constructor <;> linarith only [e,tiny_pos (j+11)]

theorem dock (D : DockAt J j M) :
    sep D.G.origin (oldDock J).origin ≤ ε ∧ len D.G.origin ≤ M := by
  have a := D.shift
  change _ ≤ (1+M)*tiny (j+11) at a
  have f : sep D.G.origin (oldDock J).origin ≤ ε :=
    by linarith only [a,h.scale,sep_nonneg D.G.origin (oldDock J).origin]
  exact ⟨f,(norm_diff _ (oldDock J).origin).trans (by
    linarith only [f,h.support,h.bound,dock_bound J])⟩

theorem point {p : Point} {i : Tile J} {k : Fin (sideCount J i)}
    (e : close ε p (reference J i k)) : len (SaddleKin.point p) ≤ M :=
  (norm_diff _ (SaddleKin.point (reference J i k))).trans ((add_le_add
    (show sep _ _ ≤ 1 from e.trans h.bound) (nominal_box J i k)).trans h.support)

end Room

namespace Folded
variable (D : Folded J j ε)

def key := (D.rim (Scheme.root J)).edge (D.frame (Scheme.root J)) (hubIndex J)
def side := ((D.rim (Scheme.root J)).original (D.frame (Scheme.root J))).side D.key
def chart := dockBasis (D.frame (Scheme.root J)) D.side

theorem read (P : Point) :
    D.chart.basis ((D.frame (Scheme.root J)).f P) = SaddleShell.bridgeCoordinates D.side P :=
  dockBasis_read _ _ _

theorem first (h : Room J j ε M) (P : Point) :
    (D.chart.basis P).1 = residual (hubPin J j) P := by
  have g : (D.rim (Scheme.root J)).Supported (D.frame (Scheme.root J))
      ((D.rim (Scheme.root J)).addr (D.frame (Scheme.root J)) D.key) (hubSide J j) := by
    rw [key,Cycle.edge_addr]
    exact D.dock
  obtain ⟨z,p⟩ := Socket.hub_near J j h.digits
  have t : 2 ≤ SaddleMount.Strip.parameter (accuracy J j) := by
    linarith only [SaddleMount.Strip.parameter_large (accuracy J j)]
  have e : (D.frame (Scheme.root J)).f = world (originPlane J j) := D.map _
  exact dock_first t (series_arm J j false).base z.unit p e g P

#print axioms first
end Folded
end PairedInteger.Strip.Topology
end
