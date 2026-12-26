import StripPositiveSocket
import StripTopologyData

noncomputable section
namespace PairedInteger.Strip.Socket
open FreeNet.Distributed FreeNet.Distributed.Twelve
open FreeNet.Distributed.Twelve.ShellScale.Schedule (build)
open SaddleMount.Strip.Source (explicit_scale wire sourceRadius radial radial_spec rootPlane normalBits)
open SaddleMount.Strip.Source.Station (supportRaw supportRaw_eq)
open SaddleMount.Strip.Positive
open SaddleMount.EffectivePlane (Plane R lift inner lift_dot)
open SaddleMount.Strip (value)
open SaddleKin (V Frame sm sq dot qDir sub)
open scoped Classical
set_option maxHeartbeats 450000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 100000
variable {m : ℕ} (J : SingleCut.Instance m) (b : Blade J)
open SaddleMount.EffectivePlane (step step_pos)
open SaddleMount.TrianglePair.Approx.Quant (unit_lift)
open SaddleKin (coords)
open ShellScale.Rational (TripleCost height_box)
open PairedInteger.Strip.Topology (bits chart_data)
variable {M : ℝ}

def centerBits (J : SingleCut.Instance m) := 25000*ShellScale.Rational.budget (bits J)

theorem center_bound :
    TripleCost (centerBits J) (coords (oldFrame J b).origin) := by
  rcases b with l|k
  · exact ((chart_data J).row l).center
  exact ((chart_data J).col k).center

theorem center_fit : len (oldFrame J b).origin ≤ 2*2^centerBits J := by
  obtain ⟨x,y,z⟩ := center_bound J b
  exact len_box (p:=(oldFrame J b).origin)
    (m:=2^centerBits J) ⟨height_box x,height_box y,height_box z⟩

def ray (a : Plane) := SaddleKin.point (lift a.1)
theorem Near.ray {a y : Plane} {k : ℕ} (t : Near k a y) :
    sq (Socket.ray y) = 1 ∧ sep (Socket.ray y) (raw a) ≤ step k := by
  refine ⟨unit_lift t.unit,?_⟩
  rw [sep,←sq_le_sq₀ (nonneg _) (step_pos _).le,len_sq]
  exact t.axis

def rootA (k : ℕ) := rootPlane (datum J) k
def rootB (k : ℕ) := rootPlane (socket J b).b k

def Input (k : ℕ) (M : ℝ) :=
  BladeHinge (oldFrame J b) (oldAngle J b) (ray (rootA J k)) (ray (rootB J b k))
    ((rootA J k).2:ℝ) ((rootB J b k).2:ℝ) (step (normalBits k)) M

theorem near (j : ℕ) :
    Near (normalBits (accuracy J j)) (datum J) (rootA J (accuracy J j)) ∧
    Near (normalBits (accuracy J j)) (socket J b).b (rootB J b (accuracy J j)) := by
  have h : j+4*allowance (socket J b)+3 ≤ accuracy J j := Nat.le_trans
    (Nat.add_le_add_left (by decide : 3 ≤ 4) _) (enough J b j)
  have u := (socket_spec J b).1.target.1.solve (Nat.le_add_right _ _) h
  exact ⟨u.1,u.2.1⟩

attribute [local irreducible] oldFrame oldAngle socket datum accuracy normalBits

theorem input (j : ℕ) (h : len (oldFrame J b).origin ≤ M) :
    Nonempty (Input J b (accuracy J j) M) := by
  obtain ⟨a,c⟩ := near J b j
  obtain ⟨u,x⟩ := a.ray
  obtain ⟨v,y⟩ := c.ray
  have x' : |((rootA J (accuracy J j)).2:ℝ) - offset (datum J)| ≤ step (normalBits (accuracy J j)) := a.offset
  have y' : |((rootB J b (accuracy J j)).2:ℝ) - offset (socket J b).b| ≤
      step (normalBits (accuracy J j)) := c.offset
  rw [normal_base J b] at x
  rw [normal_socket] at y
  rw [offset_base J b] at x'
  rw [offset_socket] at y'
  have q : step (normalBits (accuracy J j)) ≤ 1/1024 := by
    apply (ShellScale.tiny_anti (show 10 ≤ normalBits (accuracy J j) by unfold normalBits;omega)).trans
    norm_num [ShellScale.tiny]
  have t : oldAngle J b ∈ Set.Icc (11*Real.pi/24) (13*Real.pi/24) := by
    unfold oldAngle
    exact home_margin (build J) (explicit_scale J) b
  exact build_hinge u v x y x' y' h t q

#print axioms center_fit
#print axioms input
end PairedInteger.Strip.Socket
end
