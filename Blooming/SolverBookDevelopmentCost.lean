import SolverBookDevelopmentDrive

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

open Blade.Joint.Error (Close)
open Blade.Joint (orbit orbit_radius)
open Spine (wedge)

variable {x y u v a b p : Point} {ε κ η W : ℝ}

theorem impulse_dial (w : Close x 1) (h : Close y W) (m : Close (u-v) κ) :
    Close (impulse x y u.1 u.2.1 - impulse x y v.1 v.2.1) (2*κ*W) := by
  have a := (cross_size w h).widen (one_mul W).le
  have b := (cross_size w a).widen (one_mul W).le
  have c : |u.1-v.1| ≤ κ := m.coords.1
  have d : |u.2.1-v.2.1| ≤ κ := m.coords.2.1
  rw [impulse,impulse,add_sub_add_comm,← sub_smul,← sub_smul,
    show 1-u.2.1-(1-v.2.1) = -(u.2.1-v.2.1) by ring]
  refine ((a.scale _).add (b.scale _)).widen ?_
  rw [abs_neg]
  linarith only [mul_le_mul_of_nonneg_right c h.nonneg,mul_le_mul_of_nonneg_right d h.nonneg]

def price (ε η κ W : ℝ) := 3*(ε+2*η*W)+2*κ*W

theorem dial_size (a : Circle u) : |u.1|+|1-u.2.1| ≤ 3 := by
  have b := limit u
  rw [a.1] at b
  have d : |1-u.2.1| ≤ 2 := abs_le.mpr
    ⟨by linarith only [(abs_le.mp b.coords.2.1).2],by linarith only [(abs_le.mp b.coords.2.1).1]⟩
  exact (add_le_add b.coords.1 d).trans_eq (by norm_num)

theorem move_formula (x a p u : Point) :
    coords (turnAt (point x) (back x u) (point a) (point p)) - p =
      impulse (unit x) (p-a) u.1 u.2.1 := by
  have h := moved a (x+a) p u.1 u.2.1
  unfold move at h
  rwa [add_sub_cancel_right] at h

theorem altered (h : Close (a-b) ε) (r : Close (p-b) W)
    (c : Close (unit x-unit y) η) (f : 0 < radius x) (g : 0 < radius y)
    (m : Close (u-v) κ) (z : Circle u) :
    Close (coords (turnAt (point x) (back x u) (point a) (point p)) -
      coords (turnAt (point y) (back y v) (point b) (point p))) (price ε η κ W) := by
  have d : Close ((p-a)-(p-b)) ε := by rw [sub_sub_sub_cancel_left]; exact h.reverse
  have w := impulse_change c d (in_unit f) (in_unit g) r u.1 u.2.1
  have e := w.widen (mul_le_mul_of_nonneg_right (dial_size z)
    (add_nonneg h.nonneg (mul_nonneg (mul_nonneg (by norm_num) c.nonneg) r.nonneg)))
  have j := e.step (impulse_dial (in_unit g) r m)
  rw [← move_formula,← move_formula,sub_sub_sub_cancel_right] at j
  exact j

variable {L K : Linkage T} {U : Type} [TopologicalSpace U] {s t : U} {B A : ℝ}
namespace Drive

structure Budget (L K : Linkage T) (B ε η : ℝ) : Prop where
  origins : ∀ i, Close (coords (L.o i)) B
  moved : ∀ i, Close (coords (K.o i)-coords (L.o i)) ε
  axes : ∀ i, Close (unit (coords (K.d i))-unit (coords (L.d i))) η

variable (R : Drive L s) (K : Linkage T) (C : Clock s t)
    (a : R.Nearby K t κ) (d : Budget L K B ε η)
include d

theorem one_step (x : U) (i : ι) (q : V) (r : Close (coords q - coords (L.o i)) W) :
    Close (coords (turnAt (K.d i) ((R.changed K C a).spin i x) (K.o i) q) -
      coords (turnAt (L.d i) (R.spin i x) (L.o i) q)) (price ε η (2*κ) W) := by
  obtain ⟨z,m⟩ := R.estimate K C a i x
  have w := altered (d.moved i) r (d.axes i) (angle_pos K i) (angle_pos L i) m z
  rw [bearing,back_angle _ (angle_pos L i)] at w
  exact w

theorem path (x : U) (l : List ι) (q : V) (p₀ : Close (coords q) A)
    (wide : A + (2*(l.length:ℝ)+1)*B ≤ W) :
    Close (coords (orbit K.d K.o (fun i => (R.changed K C a).spin i x) l q) -
      coords (orbit L.d L.o (fun i => R.spin i x) l q))
        ((l.length:ℝ)*price ε η (2*κ) W) := by
  induction l with
  | nil => simpa [orbit] using Close.same (coords q)
  | cons i l ih =>
    rw [List.length_cons,Nat.cast_add,Nat.cast_one] at wide
    have b := (d.origins i).nonneg
    have y := (ih (by linarith only [wide,b])).pushed
      (rotation (K.d i) (K.o i) _ ((R.changed K C a).ok i x))
    have e := (orbit_radius L.d L.o (fun i => R.spin i x) (fun i => R.ok i x)
      d.origins l p₀).sub (d.origins i)
    have w := R.one_step K C a d x i _ (e.widen (show _ ≤ W by linarith only [wide,b]))
    rw [List.length_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    exact y.step w

theorem total (x : U) (i : ι) (p₀ : Close p A) (q : Close (b-p) ε)
    (wide : A + (2*((descend T i).length:ℝ)+1)*B ≤ W) :
    Close (((R.changed K C a).pose i x).f b - (R.pose i x).f p)
      (ε+((descend T i).length:ℝ)*price ε η (2*κ) W) := by
  refine (q.pushed _).step ?_
  change Close ((chain _ K.d K.o _ _ _).f (coords (point p)) -
    (chain _ L.d L.o _ _ _).f (coords (point p))) _
  rw [chain_eq,chain_eq]
  exact R.path K C a d x (descend T i) (point p) p₀ wide

#print axioms total
end Drive
end TriangleTree.Book.Development
