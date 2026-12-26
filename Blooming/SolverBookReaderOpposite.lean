import SolverBookDevelopMesh
import SolverFanJointPlane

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

open Blade.Joint (Corner)
open FanSample.Deck (vertices)
open Set (range)
namespace Reader

open Deform (Allowed place total Gap)
open Spine (ip area side turn edge radial opening size)

namespace Mass
variable {K : Set (Set α)} {s t : Set α} {x u y z : α} {a b c : ℝ}

def pack (x y z : α) (a b c : ℝ) (i : α) :=
  (if x = i then a else 0) + (if y = i then b else 0) + (if z = i then c else 0)

theorem inside (f : s ∈ K) (i : x ∈ s) (j : y ∈ s) (k : z ∈ s)
    (l : 0 ≤ a) (m : 0 ≤ b) (n : 0 ≤ c) : Allowed K (pack x y z a b c) := by
  refine ⟨fun q => ?_,s,f,fun q h => ?_⟩
  · exact add_nonneg (add_nonneg (ite_nonneg l le_rfl) (ite_nonneg m le_rfl)) (ite_nonneg n le_rfl)
  simp [pack,show x ≠ q by rintro rfl; exact h i,show y ≠ q by rintro rfl; exact h j,
    show z ≠ q by rintro rfl; exact h k]

variable [Fintype α] {p : α → Point} {d : ℝ}

theorem sum (x y z : α) (a b c : ℝ) : total (pack x y z a b c) = a+b+c := by
  simp [pack,total,Finset.sum_add_distrib]

theorem eval (p : α → Point) (x y z : α) (a b c : ℝ) :
    place p (pack x y z a b c) = a • p x + b • p y + c • p z := by
  simp [pack,place,add_smul,Finset.sum_add_distrib,ite_smul]

theorem distinct (g : Gap K p d) (l : 0 < d)
    (k : s ∈ K) (m : t ∈ K) (h : x ∈ s) (e : x ∉ t) (v : u ∈ t)
    (w : y ∈ s ∩ t) (o : z ∈ s ∩ t)
    (ac : 0 ≤ a) (eq : p x = a • p u + b • p y + c • p z)
    (one : a+b+c=1) : False := by
  have pos (r : ℝ) : 0 ≤ r+|r| := by linarith only [neg_le_abs r]
  have f := inside k h w.1 o.1 zero_le_one (abs_nonneg b) (abs_nonneg c)
  have r := inside m v w.2 o.2 ac (pos b) (pos c)
  have a' := g.mass_unique l f r (by rw [sum,sum]; linarith only [one]) (by
    rw [eval,eval,one_smul,eq,add_smul,add_smul]; abel)
  have no {q : α} (u₁ : q ∈ t) : q ≠ x := fun eq => e (eq ▸ u₁)
  have z' := congrFun a' x
  simp [pack,no w.2,no o.2,no v] at z'

theorem opposite (g : Gap K p d) (l : 0 < d)
    (k : s ∈ K) (m : t ∈ K) (h : x ∈ s) (e : x ∉ t) (v : u ∈ t)
    (w : y ∈ s ∩ t) (o : z ∈ s ∩ t)
    (f j : Face) (f₁ : f.apex = p u) (f₂ : f.lo = p y) (f₃ : f.hi = p z)
    (a₁ : j.apex = p x) (a₃ : j.hi = p z) (q : 0 < size f)
    (n : Point) (c : ℝ) (nz : 0 < Spine.sq n)
    (plane : ∀ i ∈ s ∪ t, ip n (p i) = c) :
    opening f j = 0 ∧ Spine.aligned f j ≤ 0 := by
  obtain ⟨⟨a,b⟩,eq⟩ := Blade.Joint.in_shared_plane q nz
    (by rw [f₁]; exact plane _ (.inr v))
    (by rw [f₂]; exact plane _ (.inl w.1))
    (by rw [f₃]; exact plane _ (.inl o.1)) (plane _ (.inl h))
  have ng : a < 0 := by
    by_contra! r
    simp only [Face.atPoint,f₁,f₂,f₃] at eq
    exact distinct g l k m h e v w o r eq (by ring)
  have b' : radial j = a • radial f + b • edge f := by
    rw [← Spine.bary,radial,a₁,eq,a₃,f₃]
  have small := mul_neg_of_neg_of_pos ng q
  rw [opening,Spine.aligned,b']
  refine ⟨?_,le_of_eq_of_le ?_ small.le⟩
  · simp [turn,ip,Spine.wedge]; ring
  simp [size,side,area,Spine.sq,ip,Spine.wedge]; ring

#print axioms opposite
end Mass
end Reader
end TriangleTree.Book.Development
