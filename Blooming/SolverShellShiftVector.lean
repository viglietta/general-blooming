import SolverShellShiftScalar

noncomputable section
namespace FreeNet.Distributed.Twelve.ShellScale.Code
open Complexity SaddleKin
set_option maxHeartbeats 300000

structure PointData {X : Type} (s : X → Word) (p : X → SaddlePolygon.Point) : Prop where
  fst : Scalar s (fun x => (p x).1)
  snd : Scalar s (fun x => (p x).2)

structure VectorData {X : Type} (s : X → Word) (p : X → V) : Prop where
  fst : Scalar s (fun x => (p x).x)
  snd : Scalar s (fun x => (p x).y)
  thd : Scalar s (fun x => (p x).z)

namespace VectorData
variable {X : Type} {s : X → Word} {p q d h : X → V} {t u b : X → ℝ}

theorem plus (a : VectorData s p) (e : VectorData s q) :
    VectorData s (fun x => add (p x) (q x)) :=
  ⟨a.fst.add e.fst,a.snd.add e.snd,a.thd.add e.thd⟩

theorem minus (a : VectorData s p) (e : VectorData s q) :
    VectorData s (fun x => sub (p x) (q x)) :=
  ⟨a.fst.sub e.fst,a.snd.sub e.snd,a.thd.sub e.thd⟩

theorem scale (a : VectorData s p) (e : Scalar s t) :
    VectorData s (fun x => sm (t x) (p x)) :=
  ⟨e.mul a.fst,e.mul a.snd,e.mul a.thd⟩

theorem inner (a : VectorData s p) (e : VectorData s q) :
    Scalar s (fun x => dot (p x) (q x)) :=
  ((a.fst.mul e.fst).add (a.snd.mul e.snd)).add (a.thd.mul e.thd)

theorem square (a : VectorData s p) : Scalar s (fun x => sq (p x)) :=
  a.inner a

theorem wedge (a : VectorData s p) (e : VectorData s q) :
    VectorData s (fun x => cross (p x) (q x)) :=
  ⟨(a.snd.mul e.thd).sub (a.thd.mul e.snd),
   (a.thd.mul e.fst).sub (a.fst.mul e.thd),
   (a.fst.mul e.snd).sub (a.snd.mul e.fst)⟩

theorem flatten (a : VectorData s d) (e : Scalar s t) :
    Scalar s (fun x => firstFlat (d x) (t x)) :=
  (e.add (((e.pow 2).add a.square).sqrt)).div a.square

theorem rotate (a : VectorData s d) (w : VectorData s p)
    (f : Scalar s u) (g : Scalar s b) :
    VectorData s (fun x => transform (d x) (u x) (b x) (p x)) :=
  w.plus (((a.wedge w).scale f).plus ((a.wedge (a.wedge w)).scale g))

theorem motion (a : VectorData s d) (o : VectorData s h) (r : Scalar s t)
    (w : VectorData s p) : VectorData s (fun x => turn (d x) (h x) (t x) (p x)) := by
  have k := (Scalar.one s).add (a.square.mul (r.pow 2))
  have f := ((Scalar.numeral s 2).mul r).div k
  have g := ((Scalar.numeral s 2).mul (r.pow 2)).div k
  exact o.plus (a.rotate (w.minus o) f g)

#print axioms motion
end VectorData
end FreeNet.Distributed.Twelve.ShellScale.Code
