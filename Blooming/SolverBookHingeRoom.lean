import SolverSampleShellLaw
import SolverSampleShellBay
import SolverBookBridgeProfile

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

namespace Gauge
variable {R x S t : ℝ}

theorem gain_end (S t : ℝ) : SaddleShell.gain S t 0 = spanLen S t - S := by
  simp only [SaddleShell.gain,spanLen,sq,zero_mul,sub_zero,mul_one]

theorem span_squared_end (S t : ℝ) : (spanLen S t)^2 = S^2 + t^2 :=
  Real.sq_sqrt (by positivity)

theorem span_upper (u : S ≤ 1) (p : 0 < S) (q : 0 < t) (v : t ≤ 1) :
    spanLen S t ≤ 2 := by
  apply le_of_sq_le_sq _ (by norm_num)
  rw [span_squared_end]
  linarith only [pow_le_one₀ p.le u (n:=2),pow_le_one₀ q.le v (n:=2)]

theorem span_offset (u : S ≤ 1) (p : 0 < S) (q : 0 < t) (v : t ≤ 1) :
    t^2 ≤ 3*(spanLen S t-S) := by
  have g := SaddleShell.gain_nonneg p t (show (0:ℝ) ∈ Icc (0:ℝ) 1 from ⟨le_rfl,zero_le_one⟩)
  rw [gain_end] at g
  have a := add_le_add (span_upper u p q v) u
  linarith only [mul_le_mul_of_nonneg_left a g,span_squared_end S t]

theorem force_small (p : μ ∈ Ioo (0:ℝ) (1/100)) (R : ℝ) :
    force μ R ≤ thickness μ := by
  have v := thick p
  linarith only [force_bound p R,mul_le_of_le_one_right v.1.le v.2,v.1]

theorem span_step (h : μ ∈ Ioo (0:ℝ) (1/100)) :
    0 < μ^10 ∧ μ^10 ≤ 1 := by
  exact ⟨pow_pos h.1 _,pow_le_one₀ h.1.le (by linarith only [h.2])⟩

theorem end_gain (h : μ ∈ Ioo (0:ℝ) (1/100)) (a : angle μ R ≤ 1 - x) :
    force μ R ≤ SaddleShell.gain (μ^10) (thickness μ) 0 * (1-x) := by
  have b := thick h
  have e := span_step h
  have y := angle_pos h R
  have j : (thickness μ)^3 ≤ 100 * (spanLen (μ^10) (thickness μ) - μ^10) := by
    linarith only [pow_le_pow_of_le_one b.1.le b.2 (by decide : 2 ≤ 3),
      span_offset e.2 e.1 b.1 b.2,sq_nonneg (thickness μ)]
  have t := mul_le_mul j a y.le ((pow_pos b.1 3).le.trans j)
  rw [gain_end,force]
  linarith only [t]

variable {n : ℕ} {C : Profile n μ}
  {i j : Fin (n+1)} {P : Point}

theorem room (h : Sized C R) (k : i ≠ j)
    (a : (C.K i).shift = μ^10) (b : (C.K j).shift = μ^10)
    (m : RimAt C.K j P) :
    line (C.K i) (pose (C.K j) (thickness μ) 0 P) + force μ R ≤
      spanLen (μ^10) (thickness μ) := by
  have e := end_gain C.F.small (angle_min h k)
  have c := other m.1 i
  rw [a] at c
  have w := force_small C.F.small R
  have z : thickness μ ≤ spanLen (μ^10) (thickness μ) := by
    apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
    rw [Real.sq_sqrt (by positivity)]
    exact le_add_of_nonneg_left (sq_nonneg _)
  have x := w.trans z
  rw [line_push,b]
  have t := add_le_add (mul_le_mul_of_nonneg_left e m.1.1.1)
    (mul_le_mul_of_nonneg_left x (sub_nonneg.mpr m.1.1.2))
  rw [gain_end] at t ⊢
  linarith only [c,t]

#print axioms room
end Gauge
end TriangleTree.Book.Jacket
