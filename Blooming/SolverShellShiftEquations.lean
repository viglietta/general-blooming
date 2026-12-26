import SolverShellShiftParameters
import SolverShellShiftPatch

noncomputable section
namespace FreeNet.Distributed.Twelve.ShellScale.Local
open FiniteDrawing.FiniteZero.Minimum
open BitGrid Rational SaddleKin Front
set_option maxHeartbeats 550000

variable {m : ℕ} {r : ℝ} {R : Rail r} {d : Side} {w : Window}

def spin (a : ℝ) (z : Input) := z 5*(1+a*(z 4)^2)-2*z 4
def tiltEq (a : ℝ) (z : Input) := z 6*(1+a*(z 4)^2)-2*(z 4)^2
def loEq (r : ℝ) (w : Window) (z : Input) := z 4 - Window.low r w - (z 7)^2
def hiEq (r a c : ℝ) (w : Window) (z : Input) :=
  Window.high r a c (z 4) (z 5) (z 6) w - (z 8)^2

def residual (r a c : ℝ) (w : Window) (z : Input) :=
  material z + (spin a z)^2 + (tiltEq a z)^2 + (loEq r w z)^2 + (hiEq r a c w z)^2

theorem residual_nn (r a c : ℝ) (w : Window) (z : Input) : 0 ≤ residual r a c w z :=
  add_nonneg (add_nonneg (add_nonneg (add_nonneg (material_nn z) (sq_nonneg _))
    (sq_nonneg _)) (sq_nonneg _)) (sq_nonneg _)

theorem norm_cost {a : ℝ} (h : Height m a) :
    RationalCost 2 (m+1) (fun z : Input => 1+a*(z 4)^2) := by
  have k := (RationalCost.const h).mul ((RationalCost.coord (4 : Fin 9)).pow 2)
  exact (((RationalCost.const Height.one).mono (by decide : 0 ≤ 2) le_rfl).add k).mono
    le_rfl (by omega)

theorem spin_cost {a : ℝ} (h : Height m a) :
    RationalCost 3 (m+3) (spin a) ∧ RationalCost 3 (m+3) (tiltEq a) := by
  have e := norm_cost h
  have t := RationalCost.const (ι:=Fin 9) Height.two
  have u := RationalCost.coord (4 : Fin 9)
  have f := ((RationalCost.coord 5).mul e).sub ((t.mul u).mono (by decide) le_rfl)
  have g := ((RationalCost.coord 6).mul e).sub ((t.mul (u.pow 2)).mono (by decide) le_rfl)
  exact ⟨f.mono le_rfl (by omega),g.mono le_rfl (by omega)⟩

theorem low_cost (h : Height m (Window.low r w)) :
    RationalCost 2 (m+2) (loEq r w) := by
  have f := (RationalCost.coord (4 : Fin 9)).sub ((RationalCost.const h).mono (by decide) le_rfl)
  exact ((f.mono (by decide : 1 ≤ 2) le_rfl).sub ((RationalCost.coord 7).pow 2)).mono
    le_rfl (by omega)

theorem high_cost {a c : ℝ} (k : Height m (r^10)) (p : Height m a) (t : Height m c) :
    RationalCost 2 (4*m+6) (hiEq r a c w) := by
  have x := (RationalCost.const p).mul (RationalCost.coord (6 : Fin 9))
  have y := (RationalCost.const t).mul (RationalCost.coord (5 : Fin 9))
  have f := (((RationalCost.const Height.one).mono (by decide : 0 ≤ 1) le_rfl).sub x).add y
  have a' := ((RationalCost.const k).mono (by decide : 0 ≤ 1) le_rfl).sub
    ((RationalCost.const Height.two).mul (RationalCost.coord (4 : Fin 9)))
  have e : RationalCost 2 (4*m+5)
      (fun z : Input => Window.high r a c (z 4) (z 5) (z 6) w) := by
    cases w
    · exact f.mono (by decide) (by omega)
    · exact a'.mono (by decide) (by omega)
    · exact (f.pow 2).negative.mono le_rfl (by omega)
    exact f.mono (by decide) (by omega)
  exact e.sub ((RationalCost.coord 8).pow 2)

theorem residual_cost (h : Parameters m d R) (w : Window) :
    RationalCost 10 (60*m+80) (residual r (sq (axis d R)) (rate d R) w) := by
  have a := spin_cost h.norm
  have b := low_cost (h.low w)
  have c := high_cost (w:=w) h.size h.norm h.rate
  have f := ((material_cost.mono (by decide : 4 ≤ 6) le_rfl).add (a.1.pow 2)).add (a.2.pow 2)
  have g := (f.add ((b.pow 2).mono (by decide) le_rfl)).add ((c.pow 2).mono (by decide) le_rfl)
  exact g.mono (by decide) (by omega)

theorem residual_ok {q : Input} (e : residual r (sq (axis d R)) (rate d R) w q = 0) :
    material q = 0 ∧ q 5 = U (axis d R) (q 4) ∧ q 6 = B (axis d R) (q 4) ∧
      Window.Admits d R (q 4) w := by
  let a := sq (axis d R)
  let c := rate d R
  have x := sq_nonneg (spin a q)
  have y := sq_nonneg (tiltEq a q)
  have l := sq_nonneg (loEq r w q)
  have t := sq_nonneg (hiEq r a c w q)
  have h := material_nn q
  change material q + (spin a q)^2 + (tiltEq a q)^2 + (loEq r w q)^2 + (hiEq r a c w q)^2 = 0 at e
  have f : q 5 = U (axis d R) (q 4) := by
    rw [U,eq_div_iff (chart_pos _ _).ne']
    apply sub_eq_zero.mp
    exact sq_eq_zero_iff.mp (show (spin a q)^2 = 0 by linarith only [x,y,l,t,h,e])
  have g : q 6 = B (axis d R) (q 4) := by
    rw [B,eq_div_iff (chart_pos _ _).ne']
    apply sub_eq_zero.mp
    exact sq_eq_zero_iff.mp (show (tiltEq a q)^2 = 0 by linarith only [x,y,l,t,h,e])
  have v : loEq r w q = 0 := sq_eq_zero_iff.mp (by linarith only [x,y,l,t,h,e])
  have u : hiEq r a c w q = 0 := sq_eq_zero_iff.mp (by linarith only [x,y,l,t,h,e])
  refine ⟨by linarith only [x,y,l,t,h,e],f,g,?_,?_⟩
  · exact sub_nonneg.mp ((sq_nonneg _).trans_eq (sub_eq_zero.mp v).symm)
  · rw [← f,← g]
    exact (sq_nonneg _).trans_eq (sub_eq_zero.mp u).symm

#print axioms residual_cost
#print axioms residual_ok
end FreeNet.Distributed.Twelve.ShellScale.Local
