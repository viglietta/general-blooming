import StripSocketMap
import StripSocketTerminal

noncomputable section
namespace PairedInteger.Strip.Topology
open FreeNet.Distributed FreeNet.Distributed.Twelve
open FreeNet.Distributed.Twelve.ShellScale.Code FreeNet.Distributed.Twelve.ShellScale.Schedule
open SaddleMount.EffectivePlane (Plane lift meet cross det inner lift_dot)
open SaddleMount.ExplicitNormal (dot dot_sub dot_comm positive)
open SaddleMount.Strip.Source (explicit_scale tangentPlane carryPlanes makeSide normFactor axial lateral)
open SaddleMount.Strip (parameter fresh)
open scoped Classical
set_option maxHeartbeats 290000
set_option synthInstance.maxSize 512

open SaddleMount.Strip (value)
open SaddlePolygon.Boundary (turn)
variable {m : ℕ} (J : SingleCut.Instance m) (i : Tile J)


def successor (k : ℕ) := nextId (sideCount J i) k

theorem next_step (k : Fin (sideCount J i)) : successor J i k.val = (step k).val :=
  (next_mod k.isLt).trans (step_val _).symm

theorem prev_back (k : Fin (sideCount J i)) : prevId (sideCount J i) k.val = (back k).val := by
  rw [prevId,back_eq]; split_ifs <;> omega

def Supports (k : ℕ) (a : Plane) : Prop :=
  value (label J i k) a = 0 ∧ value (label J i (successor J i k)) a = 0 ∧
    ∀ u, u < sideCount J i → k ≠ u → successor J i k ≠ u → value (label J i u) a < 0

theorem turn_at (W : View) {i j : ℕ} (hi : i < W.size) (hj : j < W.size)
    (n : i ≠ j) (d : nextId W.size i ≠ j) :
    0 < turn (W.atNum i) (W.atNum (nextId W.size i)) (W.atNum j) := by
  obtain ⟨k,l⟩ := next_number W hi
  rw [next_mod hi,←k,←l]
  let u := W.P.labels W.i (W.select j)
  apply (W.P.edge_next _).support u
  · exact fun h => num_diff W hi hj n (k.symm.trans (congrArg Subtype.val h))
  · rw [next_mod hi] at d
    exact fun h => num_diff W (Nat.mod_lt _ (by omega)) hj d (l.symm.trans (congrArg Subtype.val h))

theorem world_form (A : DividerSpine.Sheet) (z : Plane) (p q x : SaddlePolygon.Point)
    (y : SaddlePolygon.Point) :
    turn p q x * SaddleMount.EffectivePlane.inner (A.world y-A.world p) (lift z.1) =
      turn p q y * SaddleMount.EffectivePlane.inner (A.world x-A.world p) (lift z.1) -
      SaddleMount.EffectivePlane.inner (A.world q-A.world p) (lift z.1) * turn p x y := by
  rw [world_diff A y,world_diff A x,world_diff A q]
  generalize A.world (1,0)-A.world (0,0) = U
  generalize A.world (0,1)-A.world (0,0) = V
  simp [turn,SaddleMount.EffectivePlane.inner];ring

theorem val_diff (p q : Vec) (z : Plane) :
    value q z - value p z = dot (q-p) z.1 := by rw [value,value,dot_sub];ring

theorem signed_edge {k u : ℕ} {z : Plane} (hk : k < sideCount J i) (hu : u < sideCount J i)
    (p : value (label J i k) z = 0) (q : value (label J i (successor J i k)) z = 0)
    (e : value (label J i u) z < 0) : Supports J i k z := by
  let A := (build J).sheet (explicit_scale J) (initial J) i
  let W := view J i
  have a (t : ℕ) : lift (label J i t) = A.world (W.atNum t) :=
    (label_spec J i t).trans ((build J).world_eq (explicit_scale J) (initial J) i _).symm
  have b (t : ℕ) : SaddleMount.EffectivePlane.inner (A.world (W.atNum t)-A.world (W.atNum k)) (lift z.1) =
      (value (label J i t) z:ℝ) := by
    rw [←a,←a,show value (label J i t) z = dot (label J i t-label J i k) z.1
      by rw [←val_diff,p,sub_zero],←lift_dot]
    simp [lift]
  have g := turn_at W hk hu (by intro d; rw [←d,p] at e; exact lt_irrefl _ e)
    (by intro d; change successor J i k = u at d; rw [←d,q] at e; exact lt_irrefl _ e)
  refine ⟨p,q,fun v hv f r => ?_⟩
  have h := turn_at W hk hv f r
  have d := world_form A z (W.atNum k) (W.atNum (successor J i k)) (W.atNum u) (W.atNum v)
  rw [b,b,b,q,Rat.cast_zero,zero_mul,sub_zero] at d
  have t := d.trans_lt (mul_neg_of_pos_of_neg h (show (value (label J i u) z:ℝ) < 0 by exact_mod_cast e))
  exact_mod_cast neg_of_mul_neg_right t g.le

#print axioms signed_edge
end PairedInteger.Strip.Topology
end
