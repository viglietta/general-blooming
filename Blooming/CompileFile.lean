import CompileChart
import CompileIndices
import CompileGates

namespace FiniteDrawing.Compile
open Sweep Occurrence SaddleShell
variable (x : Binary.File)
def fixedWire (d : Face x) (j : Slot x d) (k : Axis) (t : Bool)
    (i : Fin (Register.count (expr x d j t k))) : Wire x :=
  ⟨d,j,k,.inr ⟨t,i⟩⟩
def moveWire (d : Face x) (j : Slot x d) (k : Axis) : Wire x := ⟨d,j,k,.inl ()⟩
def triple {A : Type} (f : Axis → A) : Tri A := (f .x,f .y,f .z)
def moving : Corners (V:=Wire x) x := fun d j =>
  triple (fun k => Poly.var (moveWire x d j k))
def pinned (t : Bool) : Corners (V:=Wire x) x := fun d j =>
  triple (fun k => pinOut (expr x d j t k) (fixedWire x d j k t))
def pins : QF (Wire x) :=
  allFin x.length fun d => allFin (x.get d).length fun j =>
    each [Axis.x,Axis.y,Axis.z] fun k =>
    each [false,true] fun t => pinTest (expr x d j t k) (fixedWire x d j k t)
def file : Chart x (Wire x) := ⟨pins x,pinned x false,pinned x true,moving x⟩
def component (p : Point) : Axis → ℝ
  | .x => p.1
  | .y => p.2.1
  | .z => p.2.2
noncomputable def lift (y : State x) : Wire x → ℝ
  | ⟨d,j,k,.inl _⟩ => component (y d j) k
  | ⟨d,j,k,.inr ⟨t,i⟩⟩ => pinAssignment (expr x d j t k) i

theorem lift_cont : Continuous (lift x) := by
  apply continuous_pi
  rintro ⟨d,j,k,(_|⟨t,i⟩)⟩
  · have a : Continuous (fun y : State x => y d j) :=
      (continuous_apply j).comp (continuous_apply d)
    cases k
    · exact a.fst
    · exact a.snd.fst
    · exact a.snd.snd
  · exact continuous_const

theorem read_cont : Continuous (file x).read := by
  refine continuous_pi fun d => continuous_pi fun j => ?_
  exact (continuous_apply (moveWire x d j .x)).prodMk
    ((continuous_apply (moveWire x d j .y)).prodMk (continuous_apply (moveWire x d j .z)))

theorem recover (y : State x) : (file x).read (lift x y) = y := by
  funext d j
  rfl

theorem pins_iff (z : Wire x → ℝ) :
    holds (Poly.ev z) (pins x) ↔ z = lift x ((file x).read z) := by
  simp only [pins,allFin_ok,each_ok,pin_ok]
  constructor
  · intro h
    funext u
    rcases u with ⟨d,j,k,(_|⟨t,i⟩)⟩
    · cases k <;> rfl
    exact h d j k (by cases k <;> simp) t (by cases t <;> simp) i
  intro h d j k _ t _ i
  exact congrFun h (fixedWire x d j k t i)

theorem pinned_view (y : State x) (t : Bool) :
    view (lift x y) x (pinned x t) = if t then finish x else start x := by
  funext d j
  have h (k : Axis) := pin_read (lift x y) (expr x d j t k) (fixedWire x d j k t) (fun _ => rfl)
  simp only [view,pinned,triple,xyz,h]
  cases t <;> rfl

theorem file_valid : (file x).Valid (lift x) :=
  ⟨lift_cont x,read_cont x,recover x,pins_iff x,fun y => pinned_view x y false,
    fun y => pinned_view x y true⟩

#print axioms file_valid
end FiniteDrawing.Compile
