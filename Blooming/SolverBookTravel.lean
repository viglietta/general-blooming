import SolverBookKick

noncomputable section
namespace TriangleTree.Book.Attach
open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open SaddleMount.AcyclicStress Finset
open scoped Classical
set_option maxHeartbeats 360000
set_option synthInstance.maxSize 512

open SaddleMount SaddleMount.DividerPose SaddleKin SupportGuard
open Pair (abs_prod)
variable {r a t s c i j m σ : ℝ}

structure Initial (r i j : ℝ) (p : V) : Prop where
  x : |p.x-i| ≤ r^14
  y : |p.y-j| ≤ r^14
  z : |p.z| ≤ 1/2

structure Total (r σ : ℝ) (p q : V) (k u : ℝ) : Prop where
  x : |q.x-p.x| ≤ k*r^40
  y : |q.y-p.y| ≤ k*r^40
  z : |q.z-p.z| ≤ k*r^40
  depth : |q.z-p.z| ≤ k*((8/r)*(2*σ))
  linear : |q.z-p.z-σ*u| ≤ k*(σ*r^13)

variable {p q : V} {H : Pivot} {k u v : ℝ}

theorem Total.nearby (d : Total r σ p q k u) (a : Initial r i j p) (b : Pair.Small r)
    (m : k ≤ 1/r) : Nearby r i j q := by
  have pr := b.pos
  have h := mul_le_mul_of_nonneg_right m (pow_pos pr 40).le
  rw [show 1/r*r^40=r^39 by field_simp] at h
  have g := h.trans (b.mono (i:=39) (j:=14) (by decide))
  constructor
  · exact (abs_sub_le _ p.x _).trans (by linarith only [d.x,a.x,g])
  · exact (abs_sub_le _ p.y _).trans (by linarith only [d.y,a.y,g])
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp d.z,abs_le.mp a.z,h,b.drop 39 0]

theorem Total.extend (d : Total r σ p q k u) (a : Initial r i j p) (b : Range r i j σ)
    (m : k ≤ 1/r) (h : Pass r i j σ H v) : Total r σ p (H.move q) (k+1) (v+u) := by
  have e := d.nearby a b.toSmall m
  obtain ⟨x,y,z,t⟩ := h.travel b e
  refine ⟨(abs_sub_le _ q.x _).trans ?_, (abs_sub_le _ q.y _).trans ?_,
    (abs_sub_le _ q.z _).trans ?_, (abs_sub_le _ q.z _).trans ?_,?_⟩
  · linarith only [x,d.x]
  · linarith only [y,d.y]
  · linarith only [z,d.z]
  · linarith only [t,d.depth]
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp (h.precise b e),abs_le.mp d.linear]

variable {J : Type} (L : J → Pivot) (w : J → ℝ)

def product (l : List J) (p : V) := l.foldr (fun j q => (L j).move q) p

theorem product_travel (a : Initial r i j p) (b : Range r i j σ)
    (l : List J) (m : (l.length:ℝ) ≤ 1/r) (h : ∀ j' ∈ l, Pass r i j σ (L j') (w j')) :
    Total r σ p (product L l p) l.length (l.map w).sum := by
  induction l with
  | nil => constructor <;> simp [product]
  | cons x l ih =>
    simp only [List.length_cons,Nat.cast_add,Nat.cast_one] at m ⊢
    have e : (l.length:ℝ) ≤ 1/r := by linarith only [m]
    exact (ih e (fun y h' => h y (List.mem_cons_of_mem _ h'))).extend a b e
      (h x List.mem_cons_self)

#print axioms product_travel
end TriangleTree.Book.Attach
