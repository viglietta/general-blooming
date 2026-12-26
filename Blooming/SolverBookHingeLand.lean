import SolverBookHingeFrame

noncomputable section
namespace TriangleTree.Book.Jacket
open SaddleShell
open scoped Classical
open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open Comparisons Comparisons.Wing FanSample Layout Spread
set_option maxHeartbeats 200000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 512

variable {k : ℕ} {I : SingleCut.Instance k} {μ : ℝ}
open Growth Growth.Cover Output Set
open BridgeMotion
set_option synthInstance.maxHeartbeats 100000

namespace Landing
open Gauge (Sized force)
variable {n : ℕ} {C : Profile n μ} {R t S p d : ℝ} {P Q : Point}
    {i j : Fin (n+1)}

def down (μ : ℝ) (P : Point) := Dock.last (μ^10) (thickness μ) P 2

def front (C : Profile n μ) (i : Fin (n+1)) (P : Point) :=
  P.2.1 = 0 ∧ (P.1 ≤ 0 ∨ loose C i P)

def pass (C : Profile n μ) (i : Fin (n+1)) (P : Point) :=
  front C i P ∨ Dock.back (μ^10) (thickness μ) P ∨ anchored C i P

theorem in_front (h : Sized C R) (e : (C.K i).shift = μ^10) (f : front C i P) :
    P.1 + force μ R ≤ spanLen (μ^10) (thickness μ) := by
  rcases f.2 with l|⟨j,Y,k,u,v,rfl⟩
  · have w := Gauge.force_small C.F.small R
    have z : thickness μ ≤ spanLen (μ^10) (thickness μ) := by
      apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
      rw [Real.sq_sqrt (by positivity)]
      exact le_add_of_nonneg_left (sq_nonneg _)
    linarith only [w,z,l]
  exact Gauge.room h k e u v

theorem ranges (S t : ℝ) : S ≤ spanLen S t ∧ t ≤ spanLen S t := by
  constructor
  · apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
    rw [Real.sq_sqrt (by positivity)]
    exact le_add_of_nonneg_right (sq_nonneg _)
  apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
  rw [Real.sq_sqrt (by positivity)]
  exact le_add_of_nonneg_left (sq_nonneg _)

theorem rear_at (a : 0 < t) (x : Q.2.1 = t) :
    Dock.last S t Q 2 = (spanLen S t + (S-Q.1),0,Q.2.2) := by
  rw [Dock.rear a x,(bridge_ends S t 0 _).2.1]

theorem bridge_at (a : 0 < t) (v : p ∈ UnitRange) (x : P.1 = p*S) (y : P.2.1 = p*t) :
    Dock.last S t P 2 = (p*spanLen S t,0,P.2.2) := by
  rw [Dock.strip a v x y,(bridge_ends S t _ 0).2.2.2]

theorem free_back (a : 0 < t) (x : P.2.1 = 0) (y : P.1+d ≤ spanLen S t)
    (q : Dock.back S t Q) : d ≤ dist (Dock.last S t P 2) (Dock.last S t Q 2) := by
  rw [Dock.fixed x,rear_at a q.1,dist_comm]
  have w : spanLen S t + (S-Q.1) - P.1 ≤ dist (spanLen S t + (S-Q.1),0,Q.2.2) P :=
    (le_abs_self _).trans (coords_le (spanLen S t + (S-Q.1),0,Q.2.2) P).1
  linarith only [w,q.2,y]

private theorem metric_expand (a b z u v w : ℝ)
    (x : |a-u| ≤ w-v) (y : |b| ≤ w-v) :
    dist ((a,b,z) : Point) (u,0,t) ≤ dist ((w,0,z) : Point) (v,0,t) := by
  simp only [Prod.dist_eq,Real.dist_eq,sub_zero]
  exact max_le ((x.trans (le_abs_self _)).trans (le_max_left _ _))
    (max_le ((y.trans (le_abs_self _)).trans (le_max_left _ _))
      ((le_max_right _ _).trans (le_max_right _ _)))

theorem side_free (h : 0 < S) (a : 0 < t) (v : p ∈ UnitRange)
    (x : P.1 = p*S) (y : P.2.1 = p*t) (u : Q.2.1 = 0) (l : Q.1 ≤ 0) :
    dist P Q ≤ dist (Dock.last S t P 2) (Dock.last S t Q 2) := by
  rw [bridge_at a v x y,Dock.fixed u]
  have A := mul_le_mul_of_nonneg_left (ranges S t).1 v.1
  have B := mul_le_mul_of_nonneg_left (ranges S t).2 v.1
  have m := metric_expand (t:=Q.2.2) P.1 P.2.1 P.2.2 Q.1 Q.1 (p*spanLen S t)
    (abs_le.mpr (by constructor <;> linarith only [A,x,l,mul_nonneg v.1 h.le]))
    (abs_le.mpr (by constructor <;> linarith only [B,y,l,mul_nonneg v.1 a.le]))
  have e : (Q.1,(0:ℝ),Q.2.2) = Q := Prod.ext rfl (Prod.ext u.symm rfl)
  rw [e] at m
  exact m

theorem side_back (h : 0 < S) (a : 0 < t) (v : p ∈ UnitRange)
    (x : P.1 = p*S) (y : P.2.1 = p*t) (q : Dock.back S t Q) :
    dist P Q ≤ dist (Dock.last S t P 2) (Dock.last S t Q 2) := by
  rw [bridge_at a v x y,rear_at a q.1,dist_comm _ (spanLen S t + (S-Q.1),0,Q.2.2),
    dist_comm P Q]
  have A := mul_le_mul_of_nonneg_left (ranges S t).1 (sub_nonneg.mpr v.2)
  have B := mul_le_mul_of_nonneg_left (ranges S t).2 (sub_nonneg.mpr v.2)
  have G := mul_nonneg (sub_nonneg.mpr v.2) h.le
  have V := mul_nonneg (sub_nonneg.mpr v.2) a.le
  have c : |Q.1-P.1| ≤ spanLen S t + (S-Q.1) - p*spanLen S t :=
    abs_le.mpr (by constructor <;> linarith only [A,x,q.2,G])
  have d : |Q.2.1-P.2.1| ≤ spanLen S t + (S-Q.1) - p*spanLen S t :=
    abs_le.mpr (by constructor <;> linarith only [B,y,q.2,q.1,V])
  simp only [Prod.dist_eq,Real.dist_eq,sub_zero]
  exact max_le ((c.trans (le_abs_self _)).trans (le_max_left _ _))
    (max_le ((d.trans (le_abs_self _)).trans (le_max_left _ _))
      ((le_max_right _ _).trans (le_max_right _ _)))

#print axioms side_free
#print axioms side_back
end Landing
end TriangleTree.Book.Jacket
