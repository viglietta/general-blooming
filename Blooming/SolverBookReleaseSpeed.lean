import SolverFanPathError
import SolverFanMeshShift

noncomputable section
namespace TriangleTree.Book.Development
open SaddleShell (Point)
open FreeNet (Spin turnAt)
open SaddleKin (V point coords)
open Spine (ip wedge lagrange sq_ge sq_smul)
open Blade.Joint.Error (Close exact_bound)
open scoped Classical
set_option maxHeartbeats 205000
variable {x y p q a b u v : Point} {r s t ε L M R : ℝ}

def radius (x : Point) := Real.sqrt (Spine.sq x)
def unit (x : Point) := (radius x)⁻¹ • x

theorem square_rad (x : Point) : radius x ^ 2 = Spine.sq x := Real.sq_sqrt (sq_ge x)

theorem limit (x : Point) : Close x (radius x) := exact_bound x

theorem limit_le (h : Close x r) : radius x ≤ r :=
  le_of_sq_le_sq (by rw [square_rad]; exact h.bound) h.nonneg

theorem limit_change (h : Close (x-y) r) : |radius x - radius y| ≤ r := by
  have a := limit_le (h.add (limit y))
  have b := limit_le (h.reverse.add (limit x))
  rw [sub_add_cancel] at a b
  exact abs_le.mpr ⟨by linarith only [b],by linarith only [a]⟩

theorem in_unit (h : 0 < radius x) : Close (unit x) 1 := by
  have z := (limit x).scale (radius x)⁻¹
  rw [abs_of_pos (inv_pos.mpr h),inv_mul_cancel₀ h.ne'] at z
  exact z

theorem unit_scaled (h : 0 < radius x) : radius x • unit x = x :=
  smul_inv_smul₀ h.ne' x

theorem unit_change (h : Close (x-y) r) (k : 0 < radius x) (d : 0 < L) (b : L ≤ radius y) :
    Close (unit x-unit y) (2*r/L) := by
  have a := ((in_unit k).scale (radius y - radius x)).add h
  rw [sub_smul,unit_scaled k,sub_add_sub_cancel] at a
  rw [show radius y • unit x-y = radius y • (unit x-unit y) by
    rw [smul_sub,unit_scaled (d.trans_le b)]] at a
  have c := a.of_scaled (d.trans_le b).ne'
  rw [abs_of_pos (d.trans_le b)] at c
  refine c.widen (le_trans (div_le_div_of_nonneg_right ?_ (d.trans_le b).le)
    (div_le_div_of_nonneg_left (mul_nonneg (by norm_num) h.nonneg) d b))
  linarith only [limit_change h.reverse]

theorem cross_size (h : Close x r) (k : Close y s) : Close (wedge x y) (r*s) := by
  refine ⟨mul_nonneg h.nonneg k.nonneg,?_⟩
  rw [mul_pow]
  change Spine.area x y ≤ _
  rw [lagrange]
  exact (sub_le_self _ (sq_nonneg _)).trans
    (mul_le_mul h.bound k.bound (sq_ge _) (sq_nonneg _))

theorem cross_change (h : Close (x-y) r) (k : Close (p-q) s)
    (w : Close x 1) (z : Close q R) :
    Close (wedge x p - wedge y q) (s+r*R) := by
  have a := (cross_size w k).add (cross_size h z)
  rw [one_mul,show wedge x (p-q) + wedge (x-y) q = wedge x p - wedge y q by
    ext <;> simp [wedge] <;> ring] at a
  exact a

def impulse (d x : Point) (s c : ℝ) :=
  s • wedge d x + (1-c) • wedge d (wedge d x)

theorem impulse_change (a : Close (x-y) r) (b : Close (p-q) s)
    (w : Close x 1) (z : Close y 1) (m : Close q R) (s₁ c₁ : ℝ) :
    Close (impulse x p s₁ c₁ - impulse y q s₁ c₁)
      ((|s₁|+|1-c₁|)*(s+2*r*R)) := by
  have d := cross_change a b w m
  have e := cross_change a d w ((cross_size z m).widen (one_mul R).le)
  unfold impulse
  rw [add_sub_add_comm,← smul_sub,← smul_sub]
  refine ((d.scale s₁).add (e.scale (1-c₁))).widen ?_
  linarith only [mul_nonneg (abs_nonneg s₁) (mul_nonneg a.nonneg m.nonneg)]

def encode (d : Point) (s c : ℝ) : Spin := (s/radius d,(1-c)/Spine.sq d)

def move (a b p : Point) (s c : ℝ) :=
  coords (turnAt (point (b-a)) (encode (b-a) s c) (point a) (point p))

theorem moved (a b p : Point) (s c : ℝ) :
    move a b p s c - p = impulse (unit (b-a)) (p-a) s c := by
  unfold move encode
  rw [← square_rad (b-a)]
  unfold impulse unit
  generalize radius (b-a) = t
  ext <;> simp only [coords,point,turnAt,SaddleKin.add,SaddleKin.sm,SaddleKin.sub,
    SaddleKin.transform,SaddleKin.cross,Prod.fst_sub,Prod.snd_sub,Prod.fst_add,Prod.snd_add,
    Prod.smul_fst,Prod.smul_snd,smul_eq_mul,wedge,div_eq_mul_inv,← inv_pow] <;> ring

theorem from_dist (h : dist x y ≤ ε) : Close (x-y) (2*ε) :=
  Deform.euclidean (by linarith only [h])

theorem to_dist (h : Close (x-y) ε) : dist x y ≤ ε := by
  simp only [dist_eq_norm,Prod.norm_def,max_le_iff,Real.norm_eq_abs]
  exact h.coords

theorem strip (lo : 0 < L) (length : L ≤ radius (b-a)) (new : 0 < radius (v-u))
    (A : dist u a ≤ ε) (B : dist v b ≤ ε) (P : dist q p ≤ ε) (lever : Close (p-a) R)
    {sn cs : ℝ} (speed : |sn|+|1-cs| ≤ M*t) :
    dist (move u v q sn cs-q) (move a b p sn cs-p) ≤ (4*ε+16*ε*R/L)*M*t := by
  have z : 0 ≤ ε := dist_nonneg.trans A
  have d := (from_dist B).sub (from_dist A)
  have e := (from_dist P).sub (from_dist A)
  rw [sub_sub_sub_comm] at d e
  have w := unit_change d new lo length
  rw [moved,moved]
  apply to_dist
  refine (impulse_change w e (in_unit new) (in_unit (lo.trans_le length)) lever sn cs).widen ?_
  have r := lever.nonneg
  rw [show 2*ε+2*ε+2*(2*(2*ε+2*ε)/L)*R = 4*ε+16*ε*R/L by ring]
  exact (mul_le_mul_of_nonneg_right speed (by positivity)).trans_eq (by ring)

#print axioms strip
end TriangleTree.Book.Development
