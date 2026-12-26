import SolverBookReleaseDrive
import SolverDeformRelease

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
open Deform (Gap Slow)

variable {U : Type} [TopologicalSpace U] {s t x : U}
    {L K : Linkage T} {Q : ι → U → Placement}
    {R : Drive L s} {M u A D B δ κ : ℝ}

def speedFee (A D B δ M : ℝ) :=
  (4*δ+16*δ*(2*B)/A)*(8*B*M/D)

namespace Drive
variable (e : R.Follows Q) (C : Clock s t) (a : R.Nearby K t κ)
    (early : C.value x = 0) (b : Release L Q x M u)
    (h : Tolerance L K A D B δ)

include b h in
omit [TopologicalSpace U] in
theorem speed_nonneg : 0 ≤ speedFee A D B δ M*u := by
  rw [speedFee, mul_assoc,div_mul_eq_mul_div,mul_assoc (8*B)]
  have d := h.nonneg
  have y := (h.upper T.root).hi.nonneg
  have z := b.speed
  have l := h.lengths
  have k := h.areas
  positivity

include e early b h in
theorem increment (i : ι) {p q : Point} (w : Close p B) (v : dist q p ≤ δ) :
    dist (((R.changed K C a).pose i x).f q - q) ((Q i x).f p - p) ≤ speedFee A D B δ M*u := by
  by_cases j : i = T.root
  · rw [j,root,b.fixed _ b.root]
    change dist (q-q) (p-p) ≤ _
    rw [sub_self,sub_self,dist_self]
    exact speed_nonneg b h
  rcases b.blocks i j with y|⟨m,k⟩
  · have r := stationary_new C a early j (same e j y) q
    rw [r,y]
    exact increment (T.parent i) w v
  obtain ⟨r,z⟩ := rolled e C a early b j m p q
  rw [r,z]
  have lever := (w.sub (h.upper i).hi).widen (show B+B ≤ 2*B by linarith)
  exact strip h.lengths (h.upper i).edge (angle_pos K i)
    (h.left i).hi (h.left i).lo v lever (swing_bound e b j m k (h.lower i) h.areas)
termination_by T.rank i
decreasing_by exact T.drops i j

variable [Fintype α] {Γ : Set (Set α)} {c v : ℝ}
    {p q : α → Point} {tag : α → ι}

def positions (Q : ι → Placement) (tag : α → ι) (p : α → Point) :=
  fun i => (Q (tag i)).f (p i)

include e early b h in
theorem lifting
    (w : ∀ i, Close (p i) B) (m : ∀ i, dist (q i) (p i) ≤ δ)
    (l : 0 ≤ v) (z : v ≤ 1) (start : Slow Γ p q v)
    (ready : Gap Γ (positions (fun i => Q i x) tag p) (c*u))
    (speed : ∀ i, dist ((Q (tag i) x).f (p i)) (p i) ≤ M*u) :
    Gap Γ (positions (fun i => (R.changed K C a).pose i x) tag q)
      (((1-v)*c - 2*v*M - 2*speedFee A D B δ M)*u) :=
  Deform.release l z start ready speed (fun i => increment e C a early b h (tag i) (w i) (m i))

#print axioms increment
#print axioms lifting
end Drive
end TriangleTree.Book.Development
