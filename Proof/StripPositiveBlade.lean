import StripPositiveArm
import StripSocketPhysical
import StripPositiveSeat

noncomputable section
namespace PairedInteger.Strip.Socket
open FreeNet.Distributed FreeNet.Distributed.Twelve
open FreeNet.Distributed.Twelve.Hinge
open SaddleMount.Strip.Source
open SaddleMount.Strip (fresh)
open SaddleMount.Strip.Positive
open SaddleMount.EffectivePlane (Plane R lift inner lift_dot step step_pos)
open SaddleMount.ExplicitNormal (dot rotate reflect)
open SaddleKin (V Frame sm sq sub add)
open scoped Classical
set_option maxHeartbeats 400000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 512
open FreeNet.Distributed.Twelve.ShellScale.Schedule (build)
open ShellScale (tiny tiny_anti)
variable {m : ℕ} (J : SingleCut.Instance m) (j : ℕ)

theorem allowances :
    groups J + j + 30 ≤ accuracy J j := by
  have h := (station_count J).2.2
  unfold accuracy shellBits sourceBits extra
  unfold stations stages at *
  omega

theorem pin_budget {i k j : ℕ} (h : i + j + 30 ≤ k) :
    i*(256*step k) + step (normalBits k) ≤ step (j+11) := by
  have b : step (normalBits k) ≤ step k := tiny_anti (by unfold normalBits;omega)
  have l : (i:ℝ)+1 ≤ 2^i := by exact_mod_cast (Nat.lt_two_pow_self (n:=i))
  let x := step k
  have c : 0 < x := step_pos k
  calc
    _ ≤ 2^8 * ((i:ℝ)+1) * x := by
      change i*(256*x) + step (normalBits k) ≤ _
      change step (normalBits k) ≤ x at b
      linarith only [b,c]
    _ ≤ 2^8 * 2^i * x :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left l (by positivity)) c.le
    _ ≤ _ := by
      rw [←pow_add,show x = 1/2^k from rfl,←mul_div_assoc,mul_one,step,
        div_le_div_iff₀ (by positivity) (by positivity),one_mul,←pow_add]
      exact pow_le_pow_right₀ (by norm_num) (by omega)

def carried (t : DividerTree.Support (groups J)) (a : Plane) :=
  carryPlanes (march J j t) (rootPlane a (accuracy J j))

theorem follow {a : Plane} (t : DividerTree.Support (groups J))
    (h : Near (normalBits (accuracy J j)) a (rootPlane a (accuracy J j))) :
    let y := carried J j t a
    sq (ray y) = 1 ∧ sep (ray y) (raw a) ≤ step (j+11) ∧
    |(y.2:ℝ) - offset a| ≤ step (j+11) := by
  let k := accuracy J j
  have z : |(rootPlane (datum J) k).2| ≤ (2:ℚ)^(k+4) :=
    (record_bound (datum J) k (normalBits k+4)).trans
      (pow_le_pow_right₀ (by norm_num) (Nat.le_add_right _ _))
  obtain ⟨u,d,f⟩ := (series_arm J j (turn t)).route_size z (depth_bound t) h.unit
  have g := pin_budget ((Nat.add_le_add_right (Nat.add_le_add_right (depth_bound t) j) 30).trans
    (allowances J j))
  intro y
  exact ⟨unit_real u,(triangle _ (ray (rootPlane a k)) _).trans
    ((add_le_add d h.ray.2).trans g),(abs_sub_le _ ((rootPlane a k).2:ℝ) _).trans
    ((add_le_add f h.offset).trans g)⟩

variable (b : Blade J) {M : ℝ}

def HingeAt (M : ℝ) :=
  let A := stand J j ((build J).D.mount b)
  let B := plate J j b
  BladeHinge (oldFrame J b) (oldAngle J b) (ray A) (ray B) A.2 B.2 (step (j+11)) M

attribute [local irreducible] oldFrame oldAngle socket datum accuracy normalBits

theorem hinge_at (h : len (oldFrame J b).origin ≤ M) :
    Nonempty (HingeAt J j b M) := by
  obtain ⟨a,c⟩ := near J b j
  obtain ⟨u,x,r⟩ := follow J j ((build J).D.mount b) a
  obtain ⟨v,y,s⟩ := follow J j ((build J).D.mount b) c
  rw [normal_base J b] at x
  rw [normal_socket] at y
  rw [offset_base J b] at r
  rw [offset_socket] at s
  have q : step (j+11) ≤ 1/1024 := by
    apply (tiny_anti (show 10 ≤ j+11 by omega)).trans
    norm_num [tiny]
  have t : oldAngle J b ∈ Set.Icc (11*Real.pi/24) (13*Real.pi/24) := by
    unfold oldAngle
    exact home_margin (build J) (explicit_scale J) b
  exact build_hinge u v x y r s h t q

def incline := aperture (ray (stand J j ((build J).D.mount b))) (ray (plate J j b))

theorem HingeAt.seated (x : HingeAt J j b M) :
    Topology.Section x.G (incline J j b)
      (stand J j ((build J).D.mount b)) (plate J j b) :=
  ⟨x.first,x.second,x.plane,x.other,by
    unfold incline
    linarith only [(SaddleShell.initial_section x.range).2.2]⟩

#print axioms hinge_at
#print axioms HingeAt.seated
end PairedInteger.Strip.Socket
end
