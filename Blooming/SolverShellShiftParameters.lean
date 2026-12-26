import SolverShellShiftControl
import SolverShellShiftLift

noncomputable section
namespace FreeNet.Distributed.Twelve.ShellScale.Local
open BitGrid SaddleKin Rational Front
set_option maxHeartbeats 550000
set_option synthInstance.maxSize 512

variable {r : ℝ} {b m : ℕ} {d : Side} {R : Rail r}

structure Parameters (m : ℕ) (d : Side) (R : Rail r) : Prop where
  axis : TripleCost m (coords (Front.axis d R))
  center : TripleCost m (coords (hinge d R 0))
  norm : Height m (sq (Front.axis d R))
  rate : Height m (Front.rate d R)
  low : ∀ w, Height m (Window.low r w)
  size : Height m (r^10)

theorem square_height {p : V} (h : TripleCost m (coords p)) : Height (6*m+2) (sq p) := by
  have f := ((h.1.mul h.1).add (h.2.1.mul h.2.1)).add (h.2.2.mul h.2.2)
  exact f.mono (by omega)

theorem dial_parameters (d : Side) (pr : Height (base b) r) (hr : RailBound (300*Rational.budget b) R) :
    Parameters (25000*Rational.budget b) d R := by
  have u := room b
  have l := base_ge b
  have f := (pr.pow 10).mul (Height.one.sub hr.slope)
  have ax : TripleCost (500*Rational.budget b) (coords (Front.axis d R)) := by
    cases d
    · exact ⟨hr.slope.neg.mono (by omega),Height.one.neg.mono (Nat.zero_le _),f.mono (by omega)⟩
    exact ⟨Height.one.mono (Nat.zero_le _),hr.slope.mono (by omega),f.mono (by omega)⟩
  have a := (Height.two.mul (pr.pow 20)).mul hr.idx
  have y := a.mul (pr.pow 10)
  have z := Height.one.sub y
  have p := Height.one.add ((z.mul hr.slope).add y)
  have k := (((pr.pow 10).mul p).add a).div z
  have e := hr.origin.add (hr.slope.mul Height.zero)
  have v := Height.one.div (pr.pow 3)
  refine ⟨⟨ax.1.mono (by omega),ax.2.1.mono (by omega),ax.2.2.mono (by omega)⟩,?_,
    (square_height (p:=Front.axis d R) ax).mono (by omega),?_,?_,(pr.pow 10).mono (by omega)⟩
  · cases d
    · exact ⟨e.mono (by omega),Height.zero.mono (Nat.zero_le _),
        (v.add ((pr.pow 10).mul (e.sub Height.zero))).mono (by omega)⟩
    exact ⟨Height.zero.mono (Nat.zero_le _),e.mono (by omega),
      (v.add ((pr.pow 10).mul (Height.zero.sub e))).mono (by omega)⟩
  · cases d
    · exact k.mono (by omega)
    exact k.neg.mono (by omega)
  · have h : Height (25000*Rational.budget b) (-(r^10)/2) :=
      ((pr.pow 10).neg.div Height.two).mono (by omega)
    intro w
    cases w
    · exact h
    · exact h
    · exact h
    exact (((pr.pow 27).mul (Height.numeral 5)).div Height.two).mono (by omega)

#print axioms dial_parameters
end FreeNet.Distributed.Twelve.ShellScale.Local
