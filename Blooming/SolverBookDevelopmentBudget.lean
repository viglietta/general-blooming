import SolverBookDevelopmentUnique
import SolverBookDevelopmentCost
import SolverBookDevelopmentNormal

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
open Spine (wedge edge radial)
variable {A D B δ : ℝ} {f F : Face} {L K : Linkage T}

structure Fit (f : Face) (A D B : ℝ) : Prop where
  edge : A ≤ radius (Spine.edge f)
  area : D ≤ radius (normal f)
  apex : Close f.apex B
  lo : Close f.lo B
  hi : Close f.hi B

structure Change (f F : Face) (δ : ℝ) : Prop where
  apex : dist F.apex f.apex ≤ δ
  lo : dist F.lo f.lo ≤ δ
  hi : dist F.hi f.hi ≤ δ

theorem shifted {x y a b : Point} (u : dist x a ≤ δ) (v : dist y b ≤ δ) :
    Close ((x-y)-(a-b)) (4*δ) := by
  have r := (from_dist u).sub (from_dist v)
  rw [sub_sub_sub_comm] at r
  exact r.widen (le_of_eq (by ring))

def axisFee (A δ : ℝ) := 8*δ/A
def normalFee (D B δ : ℝ) := 48*δ*B/D
def angleFee (A D B δ : ℝ) := axisFee A δ + 4*normalFee D B δ

theorem Change.axis (h : Change f F δ) (w : Fit f A D B)
    (a : 0 < A) (m : 0 < Spine.size F) :
    Close (unit (edge F)-unit (edge f)) (axisFee A δ) :=
  (unit_change (shifted h.lo h.hi) (edge_pos m) a w.edge).widen (le_of_eq (by
    unfold axisFee; ring))

theorem Change.normal_bound (h : Change f F δ) (w : Fit f A D B)
    (a : 0 < D) (b : 2*δ ≤ B) (m : 0 < Spine.size F) :
    Close (unit (normal F)-unit (normal f)) (normalFee D B δ) := by
  have j := shifted h.lo h.hi
  have k := shifted h.apex h.hi
  have l : Close (edge F) (4*B) := by
    have t := j.add (w.lo.sub w.hi)
    rw [sub_add_cancel] at t
    exact t.widen (by linarith only [b])
  have z := (cross_size l k).add (cross_size j (w.apex.sub w.hi))
  have eq (x y u v : Point) :
      wedge x (u-v)+wedge (x-y) v = wedge x u-wedge y v := by
    ext <;> simp [wedge] <;> ring
  change Close (wedge (edge F) (radial F-radial f) + wedge (edge F-edge f) (radial f)) _ at z
  rw [eq] at z
  exact (unit_change z (normal_pos m) a w.area).widen (le_of_eq (by unfold normalFee; ring))

structure Tolerance (L K : Linkage T) (A D B δ : ℝ) : Prop where
  lengths : 0 < A
  areas : 0 < D
  small : 2*δ ≤ B
  upper : ∀ i, Fit (L.upper i) A D B
  lower : ∀ i, Fit (L.lower i) A D B
  left : ∀ i, Change (L.upper i) (K.upper i) δ
  right : ∀ i, Change (L.lower i) (K.lower i) δ

namespace Tolerance
variable (h : Tolerance L K A D B δ)
include h

theorem budget : Drive.Budget L K B (2*δ) (axisFee A δ) :=
  ⟨fun i => (h.upper i).hi,fun i => from_dist (h.left i).hi,
    fun i => (h.left i).axis (h.upper i) h.lengths (K.joints i).first⟩

theorem nonneg : 0 ≤ δ := dist_nonneg.trans (h.left T.root).hi

theorem perturbed (i : ι) :
    Close (Drive.target K i-Drive.target L i) (angleFee A D B δ) :=
  bearing_change (L.joints i) (K.joints i) (h.budget.axes i)
    ((h.left i).normal_bound (h.upper i) h.areas h.small (K.joints i).first)
    ((h.right i).normal_bound (h.lower i) h.areas h.small (K.joints i).second)

variable {U : Type} [TopologicalSpace U] {s t : U} {Q : ι → U → Placement}
    {R : Drive L s} (e : R.Follows Q) (flat : Drive.Flat L Q t)
    (sm : angleFee A D B δ < 1)

include e flat sm in
theorem nearby : R.Nearby K t (angleFee A D B δ) := by
  refine ⟨(h.perturbed T.root).nonneg,sm,?_⟩
  intro i j
  rw [Drive.bearing,R.endpoint e flat i j]
  exact h.perturbed i

variable (C : Clock s t)

def cost (A D B δ : ℝ) (n : ℕ) :=
  2*δ + (n:ℝ)*price (2*δ) (axisFee A δ) (2*angleFee A D B δ) (B+(2*(n:ℝ)+1)*B)

theorem displacement (a : R.Nearby K t (angleFee A D B δ))
    (x : U) (i : ι) {p q : Point} (b : Close p B) (j : dist q p ≤ δ)
    {n : ℕ} (depth_limit : (descend T i).length ≤ n) :
    dist (((R.changed K C a).pose i x).f q) ((R.pose i x).f p) ≤ cost A D B δ n := by
  let W := B+(2*(n:ℝ)+1)*B
  have l : ((descend T i).length:ℝ) ≤ n := by exact_mod_cast depth_limit
  have z := b.nonneg
  have d := h.nonneg
  have w : 0 ≤ W := by unfold W; positivity
  have u : 0 ≤ axisFee A δ := (h.budget.axes i).nonneg
  have v := a.nonneg
  have k : B + (2*((descend T i).length:ℝ)+1)*B ≤ W :=
    add_le_add_right (mul_le_mul_of_nonneg_right (add_le_add_left
      (mul_le_mul_of_nonneg_left l (by norm_num : (0:ℝ) ≤ 2)) _) z) _
  exact to_dist ((R.total K C a h.budget x i b (from_dist j) k).widen
    (add_le_add_right (mul_le_mul_of_nonneg_right l (by unfold price; positivity)) _))

#print axioms nearby
#print axioms displacement
end Tolerance
end TriangleTree.Book.Development
