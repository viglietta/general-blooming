import StripPositiveDatum
import StripSocketAll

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

theorem raw_lt {a : Plane} {p : Vec} (h : value p a < 0) (n : a.1 ≠ 0) :
    dot (SaddleKin.point (lift p)) (raw a) < offset a := by
  have w : (SaddleMount.ExplicitNormal.dot p a.1 : ℝ) < a.2 := by exact_mod_cast sub_neg.mp h
  have u := mul_lt_mul_of_pos_left w (weight_pos n)
  rw [←lift_dot] at u
  change inner (lift p) (normal a) < _
  exact (show inner (lift p) (normal a) = weight a * inner (lift p) (lift a.1)
    by simp [inner,normal]; ring).trans_lt u

theorem triple_positive :
    0 < Topology.area (lift (label J (.inr b) 0)) (lift (label J (.inr b) 1))
      (lift (label J (.inr b) 2)) := by
  have d := (sizes J (.inr b)).1
  let a : Fin (sideCount J (.inr b)) := ⟨0,by omega⟩
  let x : Fin (sideCount J (.inr b)) := ⟨1,by omega⟩
  let y : Fin (sideCount J (.inr b)) := ⟨2,by omega⟩
  exact lt_of_lt_of_le (ShellScale.tiny_pos _) (Topology.nominal_area J
    (a:=a) (b:=x) (c:=y) (by intro h; exact Nat.zero_ne_one (congrArg Fin.val h))
    (by intro h; exact (show (0:ℕ) ≠ 2 by decide) (congrArg Fin.val h))
    (by intro h; exact (show (1:ℕ) ≠ 2 by decide) (congrArg Fin.val h)))

theorem dot_pair (x y u : V) : dot (sub x y) u = dot x u - dot y u := by
  simp only [dot,sub]
  ring

attribute [local irreducible] oldFrame oldAngle label socket

theorem sign_socket :
    dot (SaddleKin.point (lift (socket J b).l)) (bladeN (oldFrame J b) (oldAngle J b)) ≤
      dot (bladeN (oldFrame J b) (oldAngle J b)) (oldFrame J b).origin := by
  unfold socket
  exact normal_blade_sign J b _

theorem normal_socket : raw (socket J b).b = bladeN (oldFrame J b) (oldAngle J b) := by
  let t (j : ℕ) := SaddleKin.point (lift (label J (.inr b) j))
  let l := SaddleKin.point (lift (socket J b).l)
  obtain ⟨u,h⟩ := socket_spec J b
  have n := u.target.1.raw.2.1
  have a : sq (raw (socket J b).b) = 1 := normalized n
  have c (k) : dot (t k) (raw (socket J b).b) = offset (socket J b).b := point_raw (h k)
  have d (k) : dot (t k) (bladeN (oldFrame J b) (oldAngle J b)) =
      dot (bladeN (oldFrame J b) (oldAngle J b)) (oldFrame J b).origin := normal_blade_at J b k
  refine normal_unique (x:=sub (t 1) (t 0)) (y:=sub (t 2) (t 0)) (z:=sub l (t 0))
    (triple_positive J b) a (bladeN_sq _ _) ?_ ?_ ?_ ?_ ?_ ?_
  · rw [dot_pair,c,c,sub_self]
  · rw [dot_pair,c,c,sub_self]
  · rw [dot_pair,d,d,sub_self]
  · rw [dot_pair,d,d,sub_self]
  · rw [dot_pair,c]
    exact sub_neg.mpr (raw_lt u.entry_sign.2.2.2.1 n)
  rw [dot_pair,d]
  exact sub_nonpos.mpr (sign_socket J b)

theorem offset_socket : offset (socket J b).b =
    dot (bladeN (oldFrame J b) (oldAngle J b)) (oldFrame J b).origin := by
  have e := point_raw ((socket_spec J b).2 0)
  rw [normal_socket] at e
  exact e.symm.trans (normal_blade_at J b 0)

#print axioms normal_socket
#print axioms offset_socket
end PairedInteger.Strip.Socket
end
