import StripTopologyTrace
import StripNominalTurn
import SolverShellShiftNominal

noncomputable section
namespace PairedInteger.Strip.Topology
open FreeNet.Distributed FreeNet.Distributed.Twelve
open FreeNet.Distributed.Twelve.ShellScale.Code FreeNet.Distributed.Twelve.ShellScale.Schedule
open SaddleMount.Strip.Source (explicit_scale)
open SaddleShell.DividerMotion
open scoped Classical
set_option maxHeartbeats 420000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 100000
variable {m : ℕ} {J : SingleCut.Instance m}
open Set SaddleShell SaddleMount.Strip.Positive
open SaddleMount.EffectivePlane (lift)
open SaddleKin (V sub dot cross coords)
open SaddlePolygon.Boundary (turn)
open ShellScale (tiny tiny_anti tiny_pos tiny_le_one)
open ShellScale.Rational (TripleCost height_box sq_cost)

abbrev pt := SaddleKin.point

def area (P Q U : Point) := len (cross (sub (pt Q) (pt P)) (sub (pt U) (pt P)))

def onPlane (E : Placement) (u : SaddlePolygon.Point) : Point := E.f (u.1,u.2,0)

theorem measure (E : Placement) (u v : SaddlePolygon.Point) :
    sqDist (onPlane E v) (onPlane E u) = ShellScale.separation u v := by
  rw [onPlane,onPlane,E.rigid]
  simp [sqDist,ShellScale.separation]

theorem area_sq (P Q U : Point) : area P Q U ^ 2 = sqDist Q P * sqDist U P -
    ((sqDist Q P + sqDist U P - sqDist U Q)/2)^2 := by
  have sq (X Y : Point) : SaddleKin.sq (sub (pt X) (pt Y)) = sqDist X Y := by
    simp [SaddleKin.sq,sub,dot,sqDist,pt,SaddleKin.point,pow_two]
  have d : dot (sub (pt Q) (pt P)) (sub (pt U) (pt P)) =
      (sqDist Q P + sqDist U P - sqDist U Q)/2 := by
    simp only [dot,sub,sqDist,pt,SaddleKin.point]
    ring
  rw [area,len_sq,SaddleKin.Frame.cross_length,sq,sq,d]

theorem area_plane (E : Placement) (u v w : SaddlePolygon.Point) :
    area (onPlane E u) (onPlane E v) (onPlane E w) = |turn u v w| := by
  have h : 0 ≤ area (onPlane E u) (onPlane E v) (onPlane E w) := nonneg _
  refine (sq_eq_sq₀ h (abs_nonneg _)).mp ?_
  rw [sq_abs,area_sq,measure,measure,measure]
  unfold SaddlePolygon.Boundary.turn ShellScale.separation
  ring

theorem area_positive (A : DividerSpine.Sheet) {u v w : SaddlePolygon.Point}
    (e : turn u v w ≠ 0) : 0 < area (A.world u) (A.world v) (A.world w) := by
  change 0 < area (onPlane A.frame (A.chart.f u)) (onPlane A.frame (A.chart.f v))
    (onPlane A.frame (A.chart.f w))
  rw [area_plane,A.chart.scale]
  exact abs_pos.mpr (mul_ne_zero A.chart.regular e)

def areaBits (b : ℕ) := 8*(12*b+8)+7

theorem area_lower {P Q U : Point} {b : ℕ} (p : TripleCost b P) (q : TripleCost b Q)
    (u : TripleCost b U) (a : 0 < area P Q U) : tiny (areaBits b) ≤ area P Q U := by
  apply ShellScale.height_square_floor _ a
  rw [area_sq]
  have x := sq_cost q p
  have y := sq_cost u p
  have z := sq_cost u q
  exact ((x.mul y).sub ((((x.add y).sub z).div FreeNet.BitGrid.Height.two).pow 2)).mono
    (by unfold areaBits; omega)

variable (J)

def reference (i : Tile J) (k : Fin (sideCount J i)) := lift (label J i k.val)

theorem nominal_area {i : Tile J} {a b c : Fin (sideCount J i)}
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    tiny (areaBits (digitsNeeded J)) ≤ area (reference J i a) (reference J i b) (reference J i c) := by
  apply area_lower (label_height J i a) (label_height J i b) (label_height J i c)
  rw [label_spec,label_spec,label_spec,← Scheme.world_eq,← Scheme.world_eq,← Scheme.world_eq]
  exact area_positive _ (num_turn (view J i) a.isLt b.isLt c.isLt
    (fun e => ab (Fin.ext e)) (fun e => ac (Fin.ext e)) (fun e => bc (Fin.ext e)))

theorem nominal_box (i : Tile J) (a : Fin (sideCount J i)) :
    len (pt (reference J i a)) ≤ 2 * 2^(digitsNeeded J) := by
  obtain ⟨x,y,z⟩ := label_height J i a
  exact len_box ⟨height_box x,height_box y,height_box z⟩

variable {J}
theorem area_cost {p q r x y z : Point} {M ε : ℝ} (m : 1 ≤ M) (e : ε ≤ 1)
    (px : close ε p x) (qy : close ε q y) (rz : close ε r z)
    (u : len (pt x) ≤ 2*M) (v : len (pt y) ≤ 2*M) (w : len (pt z) ≤ 2*M) :
    area x y z ≤ area p q r + 20*M*ε := by
  have f := norm_diff (pt p) (pt x)
  have g := norm_diff (pt r) (pt z)
  unfold close at *
  have h : 0 ≤ ε := (sep_nonneg _ _).trans px
  have l : len (sub (pt y) (pt x)) ≤ 4*M :=
    (sub_le _ _).trans (by linarith only [v,u])
  have k : len (sub (pt r) (pt p)) ≤ 6*M :=
    (sub_le _ _).trans (by linarith only [w,u,f,g,px,rz,e,m])
  have a := (minus (pt y) (pt q) (pt x) (pt p)).trans
    (add_le_add ((sep_comm _ _).trans_le qy) ((sep_comm _ _).trans_le px))
  have b := (minus (pt z) (pt r) (pt x) (pt p)).trans
    (add_le_add ((sep_comm _ _).trans_le rz) ((sep_comm _ _).trans_le px))
  have c := (crossed _ _ _ _).trans (add_le_add
    (mul_le_mul l b (sep_nonneg _ _) (by linarith))
    (mul_le_mul a k (nonneg _) (by linarith)))
  exact (norm_diff _ _).trans ((add_le_add_left c _).trans_eq (by unfold area; ring))

#print axioms area_cost
#print axioms nominal_area
end PairedInteger.Strip.Topology
end
