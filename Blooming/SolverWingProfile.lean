import SolverWingEnds

noncomputable section
namespace TriangleTree.Crossing
open SaddleMount.DividerSolve
set_option maxHeartbeats 500000

open FreeNet FreeNet.Distributed SaddleMount

structure Profile where
  low : ℝ
  high : ℝ
  base : ℝ
  slope : ℝ

namespace Profile
def height (p : Profile) (t : ℝ) := p.base+p.slope*t
def uniform (b : Band) (h : ℝ) : Profile := ⟨b.lo-1/32,b.hi+1/32,h,0⟩
def regular (b : Band) := uniform b (-(3/128))
def wide (h : ℝ) := uniform full h
def tilt (b : Bool) : Profile :=
  ⟨-4-1/32,4+1/32,63/64,if b then 1/4 else -(1/4)⟩

def Covers (p : Profile) (t : ℝ) :=
  p.low + 1/32 ≤ t ∧ t + 1/32 ≤ p.high

def Logical (p : Profile) (b : Band) :=
  ∀ t, b.Contains t → p.Covers t ∧ p.height t ≤ -1/64

def Terminal (p : Profile) :=
  ∀ t, |t| ≤ 4 → p.Covers t ∧ p.height t ≤ 3

theorem ordinary (b : Band) : (regular b).Logical b := by
  intro t h
  simp only [regular,uniform,Covers,height]
  exact ⟨⟨by linarith only [h.1],by linarith only [h.2]⟩,by norm_num⟩

theorem wall_test (b : Bool) : (tilt b).Logical (FreeNet.Distributed.wall b) := by
  intro t h
  cases b <;> simp [FreeNet.Distributed.wall,Band.Contains,top,bot] at h <;>
    simp [tilt,Covers,height] <;> constructor <;> first | constructor <;> linarith | linarith

theorem wide_ok {h : ℝ} (a : h ≤ 3) : (wide h).Terminal := by
  intro t b
  simp only [wide,uniform,full,Covers,height,zero_mul,add_zero]
  exact ⟨⟨by linarith only [abs_le.mp b],by linarith only [abs_le.mp b]⟩,a⟩

theorem tilt_ok (b : Bool) : (tilt b).Terminal := by
  intro t u
  cases b <;> simp only [tilt,Covers,height,Bool.false_eq_true,↓reduceIte] <;>
    exact ⟨⟨by linarith only [abs_le.mp u], by linarith only [abs_le.mp u]⟩,
      by linarith only [abs_le.mp u]⟩

#print axioms wall_test
#print axioms tilt_ok
end Profile
end TriangleTree.Crossing
