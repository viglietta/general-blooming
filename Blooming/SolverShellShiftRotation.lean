import SolverShellShiftPatch
import SolverShellShiftParameters

noncomputable section
namespace FreeNet.Distributed.Twelve.ShellScale.Local
open FiniteDrawing.FiniteZero.Minimum
open BitGrid Rational SaddleKin Front
open SaddleShell (Point)
set_option maxHeartbeats 550000

variable {m n d : ℕ} {X Y : Input → Point}

namespace VecCost
theorem plus (a : VecCost d m X) (b : VecCost d n Y) :
    VecCost d (m+n+1) (fun z => coords (add (point (X z)) (point (Y z)))) :=
  ⟨a.1.add b.1,a.2.1.add b.2.1,a.2.2.add b.2.2⟩

theorem minus (a : VecCost d m X) (b : VecCost d n Y) :
    VecCost d (m+n+1) (fun z => coords (sub (point (X z)) (point (Y z)))) :=
  ⟨a.1.sub b.1,a.2.1.sub b.2.1,a.2.2.sub b.2.2⟩

theorem times (a : VecCost d m X) (i : Fin 9) :
    VecCost (1+d) (0+m) (fun z => coords (sm (z i) (point (X z)))) :=
  ⟨(RationalCost.coord i).mul a.1,(RationalCost.coord i).mul a.2.1,
    (RationalCost.coord i).mul a.2.2⟩

theorem crossed {A : V} (a : TripleCost n (coords A)) (b : VecCost d m X) :
    VecCost d (2*(m+n)+1) (fun z => coords (cross A (point (X z)))) := by
  have t := vec_const a
  exact ⟨((t.2.1.mul b.2.2).sub (t.2.2.mul b.2.1)).mono (by omega) (by omega),
    ((t.2.2.mul b.1).sub (t.1.mul b.2.2)).mono (by omega) (by omega),
    ((t.1.mul b.2.1).sub (t.2.1.mul b.1)).mono (by omega) (by omega)⟩
end VecCost

def orbit (A H : V) (X : Input → Point) (z : Input) : Point :=
  coords (add H (transform A (z 5) (z 6) (sub (point (X z)) H)))

theorem orbit_cost {A H : V} (a : TripleCost m (coords A)) (h : TripleCost m (coords H))
    (p : VecCost 4 (3*m+4) X) : VecCost 5 (60*m+80) (orbit A H X) := by
  have v := p.minus ((vec_const h).mono (by decide : 0 ≤ 4) le_rfl)
  have u := VecCost.crossed (A:=A) a v
  have w := VecCost.crossed (A:=A) a u
  have t := (u.times 5).plus (w.times 6)
  have e := (v.mono (by decide : 4 ≤ 5) le_rfl).plus t
  exact (((vec_const h).mono (by decide : 0 ≤ 5) le_rfl).plus e).mono le_rfl (by omega)

theorem orbit_exact {A H : V} {z : Input} {q : ℝ}
    (u : z 5 = U A q) (b : z 6 = B A q) :
    orbit A H X z = coords (turn A H q (point (X z))) := by
  rw [orbit,u,b]
  rfl

#print axioms orbit_cost
end FreeNet.Distributed.Twelve.ShellScale.Local
