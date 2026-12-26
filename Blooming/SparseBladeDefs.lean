import MountProfiles

noncomputable section
namespace SaddleMount.Pair

variable (p : Pair)

def loL := p.j + p.D*p.B.lo - p.D/32
def hiL := p.j + p.D*p.B.hi + p.D/32
def cutL (y : ℝ) := p.h + p.l*(y-p.j) - p.g/64

def loR := p.i + p.D*p.A.lo - p.D/32
def hiR := p.i + p.D*p.A.hi + p.D/32
def cutR (u : ℝ) := p.h - p.k*(u-p.i) + p.g/64

def tipL (b : Bool) : ℝ × ℝ :=
  let y := if b then p.hiL else p.loL
  (y,p.cutL y)

def tipR (b : Bool) : ℝ × ℝ :=
  let u := if b then p.hiR else p.loR
  (u,p.cutR u)

def openL (r y z : ℝ) :=
  p.loL < y ∧ y < p.hiL ∧ p.cutL y < z ∧ z < r^6

def openR (r u w : ℝ) :=
  p.loR < u ∧ u < p.hiR ∧ -(r^6) < w ∧ w < p.cutR u

end SaddleMount.Pair
