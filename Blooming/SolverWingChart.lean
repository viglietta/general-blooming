import SolverSamplePoint
import SolverWingApply

noncomputable section
namespace TriangleTree.Crossing
open SaddleMount.DividerSolve
set_option maxHeartbeats 500000

open SaddleKin
open FanSample (longitudinal support signed)
open Book.Attach (tangent)

structure Chart where
  r : ℝ
  i : ℕ
  j : ℕ
  a : ℝ
  p : Profile
  t : ℝ
  Z : ℝ
  tip : V
  pos : 0 < r
  zoom : 0 < Z
  covers : p.Covers t
  incident : tip.x = FanSample.center i + alpha (tangent r i) (r^10) a*tip.y + tangent r i*tip.z

namespace Chart
variable (c : Chart)

def v := longitudinal c.r c.j c.t
def base := support c.r c.i c.j c.v
def grade := tangent c.r c.j + c.r^20*c.p.slope
def line (y : ℝ) := c.base + c.r^44*c.p.height c.t + c.grade*(y-c.v)
def headroom := c.tip.z-c.line c.tip.y

def lower := signed c.r c.i c.j c.a c.p c.p.low
def upper := signed c.r c.i c.j c.a c.p c.p.high
def triangle (b : Bool) : Face := ⟨orient b c.tip,orient b c.lower,orient b c.upper⟩

theorem on_line (u : ℝ) :
    (signed c.r c.i c.j c.a c.p u).z =
      c.line (signed c.r c.i c.j c.a c.p u).y := by
  simp only [signed,FanSample.height,line,base,grade,support,v,longitudinal,Profile.height]
  ring

theorem distances :
    c.r^24 / 32 ≤ c.v-c.lower.y ∧ c.r^24 / 32 ≤ c.upper.y-c.v := by
  have p := pow_pos c.pos 24
  obtain ⟨a,b⟩ := c.covers
  simp only [v,lower,upper,signed,longitudinal]
  constructor
  · linarith only [mul_le_mul_of_nonneg_left a p.le]
  · linarith only [mul_le_mul_of_nonneg_left b p.le]

def window (h : 0 < c.headroom) : Window where
  lo := c.lower.y
  hi := c.upper.y
  tip := c.tip.y
  center := c.v
  excess := c.r^44*c.p.height c.t / c.Z
  tilt := c.grade / c.Z
  depth := c.headroom / c.Z
  wide := by linarith only [c.distances.1,c.distances.2,pow_pos c.pos 24]
  behind := div_pos h c.zoom

theorem rise (h : 0 < c.headroom) (u z : ℝ) :
    c.headroom*((c.window h).weights u z).a + c.r^44*c.p.height c.t + c.grade*u = c.Z*z := by
  have q := (c.window h).lifting u z
  change c.headroom / c.Z * _ + c.r^44*c.p.height c.t / c.Z + c.grade/c.Z*u = z at q
  have hz := c.zoom.ne'
  field_simp at q
  linarith only [q]

#print axioms rise
end Chart
end TriangleTree.Crossing
