import RootFixed

noncomputable section
namespace FreeNet
open SaddleKin SaddleShell

structure Tripod where
  o : Point
  y : Point
  z : Point
  d : ℝ
  pos : 0 < d
  oy : sqDist o y = d^2
  oz : sqDist o z = d^2
  yz : sqDist y z = 2*d^2

namespace Tripod
open SaddleKin.Frame
def step (p q : Point) (δ : ℝ) := sm (1/δ) (sub (xyz q) (xyz p))

theorem length (p q : Point) (δ : ℝ) : sq (step p q δ) = sqDist p q / δ^2 := by
  simp only [SaddleKin.sq,dot,step,xyz,sm,sub,sqDist]
  ring

theorem polarization (p q u : Point) (δ : ℝ) :
    dot (step p q δ) (step p u δ) =
      (sqDist p q + sqDist p u - sqDist q u)/(2*δ^2) := by
  simp only [dot,step,xyz,sm,sub,sqDist]
  ring

variable (T : Tripod)

def frame : SaddleKin.Frame where
  origin := xyz T.o
  y := step T.o T.y T.d
  z := step T.o T.z T.d
  sy := by rw [length,T.oy,div_self (pow_pos T.pos _).ne']
  sz := by rw [length,T.oz,div_self (pow_pos T.pos _).ne']
  orth := by rw [polarization,T.oy,T.oz,T.yz]; ring

theorem projection (p q u : Point) (δ : ℝ) :
    dot (step p q δ) (sub (xyz u) (xyz p)) =
      (sqDist p q + sqDist p u - sqDist q u)/(2*δ) := by
  simp only [dot,step,xyz,sm,sub,sqDist]
  ring

theorem identifies (u : Point) (a b : ℝ) (ho : sqDist T.o u = a^2+b^2)
    (hy : sqDist T.y u = (a-T.d)^2+b^2) (hz : sqDist T.z u = a^2+(b-T.d)^2) :
    T.frame.basis u = (0,a,b) := by
  have hd := T.pos
  have eq1 : (T.frame.basis u).2.1 = a := by
    change dot (step T.o T.y T.d) (sub (xyz u) (xyz T.o)) = a
    rw [projection,ho,hy,T.oy]
    field_simp
    ring
  have eq2 : (T.frame.basis u).2.2 = b := by
    change dot (step T.o T.z T.d) (sub (xyz u) (xyz T.o)) = b
    rw [projection,ho,hz,T.oz]
    field_simp
    ring
  have origin : T.frame.basis T.o = (0,0,0) := by
    change T.frame.localize (xyz T.o) = _
    simp [localize,frame,sub,dot]
  have len := T.frame.rigid T.o u
  rw [origin] at len
  refine Prod.ext ?_ (Prod.ext eq1 eq2)
  unfold sqDist at len
  rw [eq1,eq2] at len
  unfold sqDist at ho
  exact sq_eq_zero_iff.mp (by nlinarith)

end Tripod
end FreeNet
