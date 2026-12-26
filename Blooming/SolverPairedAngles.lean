import SolverPairedCharts
import SolverPairedJoints

noncomputable section
namespace FreeNet.Distributed.Twelve.ShellScale.Code.Paired
open Real Complexity SaddleKin
set_option maxHeartbeats 450000
set_option synthInstance.maxSize 512

variable {Ω : Type} {s : Ω → Word} {a b r : Ω → ℝ}

namespace Angle

theorem plus (p : Angle s a) (q : Angle s b) : Angle s (fun x => a x + b x) :=
  ⟨((p.c.mul q.c).sub (p.u.mul q.u)).change (fun _ => (cos_add _ _).symm),
   ((p.u.mul q.c).add (p.c.mul q.u)).change (fun _ => (sin_add _ _).symm)⟩

theorem minus (p : Angle s a) (q : Angle s b) : Angle s (fun x => a x - b x) :=
  ⟨((p.c.mul q.c).add (p.u.mul q.u)).change (fun _ => (cos_sub _ _).symm),
   ((p.u.mul q.c).sub (p.c.mul q.u)).change (fun _ => (sin_sub _ _).symm)⟩

theorem quarter (s : Ω → Word) : Angle s (fun _ => π/2) :=
  ⟨(Scalar.zero s).change (fun _ => cos_pi_div_two.symm),
   (Scalar.one s).change (fun _ => sin_pi_div_two.symm)⟩

theorem arc (p : Scalar s a) : Angle s (fun x => arctan (a x)) := by
  have d := ((Scalar.one s).add (p.pow 2)).sqrt
  exact ⟨((Scalar.one s).div d).change (fun _ => by rw [cos_arctan]),
    (p.div d).change (fun _ => by rw [sin_arctan])⟩

theorem blade (d : Side) {R : ∀ x, Rail (r x)}
    (h : RailData s R) (p : Scalar s a) :
    Angle s (fun x => Front.inclination d (R x) (a x)) := by
  have norm := (h.axis d).square.sqrt
  have u := arc (norm.mul p)
  have v := arc ((h.rate d).div norm)
  exact ((quarter s).plus ((u.plus u).minus v)).change fun _ =>
    by rw [Front.inclination,angle,two_mul]

end Angle

theorem swinging_frame (d : Side) {C : Ω → DividerSpine.Chain} {m : Ω → ℕ}
    (h : ChainData s C) (hr : Scalar s r) (w : Count s m) :
    FrameData s (fun x => Scheme.lineFrame d (r x)
      (DividerLine.slopeAt (C x) (m x)) (DividerLine.aimAt (C x) (m x))) := by
  have t := Count.sub w (Count.const s 2)
  have k := Count.add t (Count.const s 1)
  exact line_frame d hr (((h.gradient _ k).add (h.adjustment t)).mul h.width)
    ((h.entry _ k).add ((Scalar.one s).div (Scalar.numeral s 2)))

#print axioms Angle.blade
#print axioms swinging_frame
end FreeNet.Distributed.Twelve.ShellScale.Code.Paired
