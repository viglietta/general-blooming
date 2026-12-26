import SolverBookHingeLand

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

theorem bridge_travel (m : μ ∈ Ioo (0:ℝ) (1/100)) (v : p ∈ UnitRange)
    (x : P.1 = p*μ^10) (y : P.2.1 = p*thickness μ) : dist P (down μ P) ≤ 2*p := by
  have a := Gauge.thick m
  have b := Gauge.span_step m
  have u := mul_le_mul_of_nonneg_left (Gauge.span_upper b.2 b.1 a.1 a.2) v.1
  have e := mul_le_mul_of_nonneg_left (ranges (μ^10) (thickness μ)).1 v.1
  have z := mul_le_mul_of_nonneg_left a.2 v.1
  rw [down,bridge_at a.1 v x y]
  simp only [Prod.dist_eq,Real.dist_eq,x,y,sub_zero,sub_self,abs_zero]
  exact max_le (abs_le.mpr (by
      constructor <;> linarith only [e,u,v.1,mul_nonneg v.1 b.1.le]))
    (max_le (by rw [abs_of_nonneg (mul_nonneg v.1 a.1.le)]; linarith only [v.1,z])
      (by linarith only [v.1]))

theorem mixed (m : μ ∈ Ioo (0:ℝ) (1/100)) (v : p ∈ UnitRange)
    (x : P.1 = p*μ^10) (y : P.2.1 = p*thickness μ)
    (f : Q.2.1 = 0) (a : force μ R*p ≤ dist (down μ P) Q) :
    force μ R * dist P Q ≤ 3*dist (down μ P) (down μ Q) := by
  rw [show down μ Q = Q from Dock.fixed f _ _ _]
  have z : dist P Q ≤ 2*p + dist (down μ P) Q :=
    (dist_triangle _ _ _).trans (add_le_add_left (bridge_travel m v x y) _)
  have s : force μ R ≤ 1 := by linarith only [Gauge.tiny m R]
  linarith only [mul_le_mul_of_nonneg_left z (Gauge.force_pos m R).le,
    mul_le_of_le_one_left (show 0 ≤ dist (down μ P) Q from dist_nonneg) s,a]

theorem anchor_shape (e : (C.K i).shift = μ^10) (a : RimAt C.K i P) :
    let X := (frame (C.K i)).f (placed (thickness μ) P)
    X.1 = P.2.2 * μ^10 ∧ X.2.1 = P.2.2 * thickness μ := by
  exact ⟨a.own.trans (by rw [e,mul_comm]),rfl⟩

theorem alike (m : μ ∈ Ioo (0:ℝ) (1/100)) {l : Layer}
    (x : fits (μ^10) (thickness μ) l P) (y : fits (μ^10) (thickness μ) l Q) :
    dist P Q ≤ 2*dist (down μ P) (down μ Q) := by
  have h := (Gauge.span_step m).1
  have t := (Gauge.thick m).1
  rw [down,down,← at_point h t x,← at_point h t y]
  exact closer _ _ _

theorem price (h : Sized C R) (e : (C.K i).shift = μ^10)
    (w : d ≤ 1) (g : d/2 ≤ dist P Q) (a : pass C i P) (b : pass C i Q) :
    force μ R*d/16 ≤ dist (down μ P) (down μ Q) := by
  have m := C.F.small
  have r := (Gauge.span_step m).1
  have t := (Gauge.thick m).1
  have u := mul_le_mul_of_nonneg_left g (Gauge.force_pos m R).le
  have l := mul_le_of_le_one_left (show 0 ≤ dist P Q from dist_nonneg)
    (show force μ R ≤ 1 from by linarith only [Gauge.tiny m R])
  have z := mul_le_of_le_one_right (Gauge.force_pos m R).le w
  have s : 0 ≤ dist (down μ P) (down μ Q) := dist_nonneg
  rcases a with a|a|⟨X,x,rfl⟩ <;> rcases b with b|b|⟨Y,y,rfl⟩
  · linarith only [alike (l:=.front) m a.1 b.1,s,u,l]
  · have q : force μ R ≤ dist (down μ P) (down μ Q) :=
      free_back t a.1 (in_front h e a) b
    linarith only [s,z,q]
  · obtain ⟨j,k⟩ := anchor_shape e y
    rw [dist_comm] at s u l ⊢
    rcases a.2 with o|o
    · have q := side_free r t y.1.1 j k a.1 o
      unfold down at s ⊢
      linarith only [s,u,l,q]
    linarith only [s,u,mixed m y.1.1 j k a.1 (separate h e y o)]
  · have q : force μ R ≤ dist (down μ Q) (down μ P) :=
      free_back t b.1 (in_front h e b) a
    rw [dist_comm] at q
    linarith only [s,z,q]
  · linarith only [alike (l:=.back) m a b,s,u,l]
  · obtain ⟨j,k⟩ := anchor_shape e y
    rw [dist_comm] at s u l ⊢
    unfold down at s ⊢
    linarith only [s,u,l,side_back r t y.1.1 j k a]
  · obtain ⟨j,k⟩ := anchor_shape e x
    rcases b.2 with o|o
    · unfold down at s ⊢
      linarith only [s,u,l,side_free r t x.1.1 j k b.1 o]
    linarith only [s,u,mixed m x.1.1 j k b.1 (separate h e x o)]
  · obtain ⟨j,k⟩ := anchor_shape e x
    unfold down at s ⊢
    linarith only [s,u,l,side_back r t x.1.1 j k b]
  · have q := alike (l:=.side) m
      ⟨_,x.1.1,anchor_shape e x⟩ ⟨_,y.1.1,anchor_shape e y⟩
    linarith only [s,u,l,q]

#print axioms price
end Landing
end TriangleTree.Book.Jacket
