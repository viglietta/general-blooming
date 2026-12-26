import SolverBookDevelopmentDrive
import SolverSpineRotation

noncomputable section
namespace TriangleTree.Book.Development
open Growth (Rooted Patch)
open FreeNet (Spin turnAt)
open SaddleKin (point coords V)
open SaddleShell (Placement Point)
open Blade.Joint (chain chain_eq shadow shadow_eq rotation chain_cont ContinuousAtPoints)
open Crossing (transport)
open scoped Classical
set_option maxHeartbeats 195000
set_option synthInstance.maxSize 512
variable {ι α : Type} {T : Rooted ι} {P : Patch ι α} {i j : ι}

open Blade.Joint.Error (Close norm_coords)
open Spine (ip wedge edge radial area size opening aligned sq_ge normPair side turn
  ip_scaled normal_cross lagrange)

variable {x y u v : Point} {r s a b : ℝ}
    {f g F G : Face}

def normal (f : Face) := wedge (edge f) (radial f)

theorem normal_pos (h : 0 < size f) : 0 < radius (normal f) := Real.sqrt_pos.mpr h

theorem edge_pos (h : 0 < size f) : 0 < radius (edge f) := Real.sqrt_pos.mpr (Spine.edge_pos h)

theorem wedge_scaled (u v : Point) (a b : ℝ) :
    wedge (a • u) (b • v) = (a*b) • wedge u v := by
  ext <;> simp [wedge] <;> ring

def readAngle (f g : Face) : Point :=
  (ip (wedge (unit (normal f)) (unit (normal g))) (unit (edge f)),
    -ip (unit (normal f)) (unit (normal g)),0)

theorem Joint.read (h : Joint f g) :
    angle (edge f) (flatten f g) = readAngle f g := by
  have d : edge g = edge f := by rw [edge,edge,h.lo,h.hi]
  have n : normPair f g = radius (normal f)*radius (normal g) :=
    Real.sqrt_mul h.first.le _
  have p : wedge (normal f) (normal g) = opening f g • edge f := by
    unfold normal
    rw [d]
    exact normal_cross _ _ _
  have q : ip (normal f) (normal g) = aligned f g := by
    unfold normal
    rw [d]
    rfl
  rw [angle,h.real_part,readAngle,unit,unit,unit,wedge_scaled,p,smul_smul,ip_scaled,
    ip_scaled,q]
  have e := edge_pos h.first
  have k := normal_pos h.first
  have l := normal_pos h.second
  change (radius (edge f)*(opening f g/normPair f g), -(aligned f g/normPair f g), (0:ℝ)) =
    (_,_,_)
  rw [n,show ip (edge f) (edge f) = radius (edge f)^2 from (square_rad _).symm]
  ext <;> field_simp

theorem inner_size (p : Close x a) (q : Close y b) : |ip x y| ≤ a*b := by
  have d : 0 ≤ area x y := sq_ge _
  rw [lagrange] at d
  apply abs_le_of_sq_le_sq _ (mul_nonneg p.nonneg q.nonneg)
  rw [mul_pow]
  exact (sub_nonneg.mp d).trans (mul_le_mul p.bound q.bound (sq_ge _) (sq_nonneg _))

theorem inner_change (p : Close (x-y) r) (q : Close (u-v) s)
    (w : Close x 1) (z : Close v 1) : |ip x u-ip y v| ≤ s+r := by
  rw [show ip x u-ip y v = ip x (u-v)+ip (x-y) v by simp [ip]; ring]
  exact (abs_add_le _ _).trans ((add_le_add (inner_size w q) (inner_size p z)).trans_eq
    (by ring))

theorem planar_size {x y : ℝ} (p : |x| ≤ r) (q : |y| ≤ s) :
    Close (x,y,0) (r+s) := by
  have a := (abs_nonneg _).trans p
  have b := (abs_nonneg _).trans q
  refine ⟨add_nonneg a b,?_⟩
  rw [norm_coords]
  simp only
  have c := pow_le_pow_left₀ (abs_nonneg _) p 2
  have d := pow_le_pow_left₀ (abs_nonneg _) q 2
  rw [sq_abs] at c d
  linarith only [c,d,mul_nonneg a b]

theorem bearing_change (h : Joint f g) (k : Joint F G)
    (e : Close (unit (edge F)-unit (edge f)) r)
    (p : Close (unit (normal F)-unit (normal f)) s)
    (q : Close (unit (normal G)-unit (normal g)) s) :
    Close (angle (edge F) (flatten F G) - angle (edge f) (flatten f g)) (r+4*s) := by
  have w := in_unit (normal_pos k.first)
  have z := in_unit (normal_pos h.second)
  have m := (cross_size w (in_unit (normal_pos k.second))).widen (one_mul _).le
  have u := inner_change (cross_change p q w z) e m (in_unit (edge_pos h.first))
  have v := inner_change p q w z
  rw [k.read,h.read]
  have m₁ (c d : ℝ) (j : |c-d| ≤ s+s) : |-c - -d| ≤ s+s := by
    rw [neg_sub_neg,abs_sub_comm]; exact j
  have n := (planar_size u (m₁ _ _ v)).widen (show _ ≤ r + 4*s from le_of_eq (by ring))
  change Close ((_,_,(0:ℝ)) - (_,_,(0:ℝ)) : Point) _
  rw [show ∀ a b c d : ℝ, ((a,b,(0:ℝ)) - (c,d,(0:ℝ)) : Point) = (a-c,b-d,0) by
    intro a b c d; ext <;> simp]
  exact n

#print axioms Joint.read
#print axioms bearing_change
end TriangleTree.Book.Development
