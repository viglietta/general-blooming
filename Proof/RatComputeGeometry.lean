import RatCompute
import EffectivePlaneShell

namespace PairedInteger
open Complexity FiniteDrawing.Compile.Serial SaddleMount ExplicitNormal EffectivePlane

def planeCode (p : Plane) := pairWords (vcode p.1) (qcode p.2)

abbrev PlaneQ {X : Type} (s : X → Word) (p : X → Plane) :=
  Computes s (fun x => planeCode (p x))

variable {X : Type} {s : X → Word} {a b c u : X → V} {t : X → ℚ}
  {p q r : X → Plane}

theorem VecQ.const (s : X → Word) (b : V) : VecQ s (fun _ => b) :=
  Computes.const _ _

theorem VecQ.add (f : VecQ s a) (g : VecQ s b) : VecQ s (fun i => a i + b i) :=
  VecQ.mk (f.x.add g.x) (f.y.add g.y) (f.z.add g.z)

theorem VecQ.sub (f : VecQ s a) (g : VecQ s b) : VecQ s (fun i => a i - b i) :=
  VecQ.mk (f.x.sub g.x) (f.y.sub g.y) (f.z.sub g.z)

theorem VecQ.neg (f : VecQ s a) : VecQ s (fun i => -a i) :=
  VecQ.mk f.x.neg f.y.neg f.z.neg

theorem VecQ.smul (f : VecQ s a) (h : Q s t) : VecQ s (fun i => t i • a i) :=
  VecQ.mk (h.mul f.x) (h.mul f.y) (h.mul f.z)

theorem VecQ.dot (f : VecQ s a) (g : VecQ s b) : Q s (fun i => ExplicitNormal.dot (a i) (b i)) := by
  unfold ExplicitNormal.dot
  rat_compute

theorem VecQ.cross (f : VecQ s a) (g : VecQ s b) :
    VecQ s (fun i => EffectivePlane.cross (a i) (b i)) := by
  unfold EffectivePlane.cross
  rat_compute

theorem VecQ.distSq (f : VecQ s a) (g : VecQ s b) : Q s (fun i => distSq (a i) (b i)) :=
  (f.sub g).dot (f.sub g)

theorem VecQ.reflect (f : VecQ s a) (g : VecQ s b) :
    VecQ s (fun i => reflect (a i) (b i)) :=
  g.sub (f.smul (((Q.const _ 2).mul (g.dot f)).div (f.dot f)))

theorem VecQ.rotate (f : VecQ s a) (g : VecQ s b) (h : VecQ s u) :
    VecQ s (fun i => rotate (a i) (b i) (u i)) :=
  (f.add g).reflect (f.reflect h)

theorem VecQ.turn (o : VecQ s c) (f : VecQ s a) (g : VecQ s b) (h : VecQ s u) :
    VecQ s (fun i => turn (c i) (a i) (b i) (u i)) :=
  o.add (f.rotate g (h.sub o))

theorem VecQ.seed (f : VecQ s a) (g : VecQ s b) : VecQ s (fun i => seed (a i) (b i)) := by
  apply (((f.dot g).le (Q.const s 0)).choose f f.neg).change
  intro x
  simp only [List.headD_cons,decide_eq_true_eq,EffectivePlane.seed,apply_ite vcode]

theorem VecQ.snap (f : VecQ s a) (g : VecQ s b) : VecQ s (fun i => snap (a i) (b i)) :=
  ((f.seed g).sub g).reflect (f.seed g)

theorem VecQ.project (f : VecQ s a) (g : VecQ s b) : VecQ s (fun i => project (a i) (b i)) :=
  g.sub (f.smul ((g.dot f).div (f.dot f)))

theorem VecQ.transmit (f : VecQ s a) (g : VecQ s b) (h : VecQ s u) :
    VecQ s (fun i => transmit (a i) (b i) (u i)) := f.snap (g.project h)

theorem VecQ.free (f : VecQ s a) : VecQ s (fun i => free (a i)) :=
  (VecQ.const _ (1,0,0)).snap f

theorem PlaneQ.mk (f : VecQ s a) (g : Q s t) : PlaneQ s (fun i => (a i,t i)) := f.pair g

theorem PlaneQ.normal (f : PlaneQ s p) : VecQ s (fun i => (p i).1) := f.fst
theorem PlaneQ.height (f : PlaneQ s p) : Q s (fun i => (p i).2) := f.snd

theorem VecQ.pencil (f : VecQ s a) (g : VecQ s b) (h : VecQ s c) (j : VecQ s u) :
    PlaneQ s (fun i => pencil (a i) (b i) (c i) (u i)) :=
  PlaneQ.mk (f.transmit (h.sub g) j) (g.dot (f.transmit (h.sub g) j))

theorem PlaneQ.det (f : PlaneQ s p) (g : PlaneQ s q) (h : PlaneQ s r) :
    Q s (fun i => det (p i) (q i) (r i)) :=
  f.normal.dot (g.normal.cross h.normal)

theorem PlaneQ.rhs (f : PlaneQ s p) (g : PlaneQ s q) (h : PlaneQ s r) :
    VecQ s (fun i => rhs (p i) (q i) (r i)) :=
  (((g.normal.cross h.normal).smul f.height).add ((h.normal.cross f.normal).smul g.height)).add
    ((f.normal.cross g.normal).smul h.height)

theorem PlaneQ.meet (f : PlaneQ s p) (g : PlaneQ s q) (h : PlaneQ s r) :
    VecQ s (fun i => meet (p i) (q i) (r i)) :=
  (f.rhs g h).smul (f.det g h).inv

theorem PlaneQ.offset (f : PlaneQ s p) (h : Q s t) :
    PlaneQ s (fun i => offset (p i) (t i)) :=
  PlaneQ.mk f.normal (f.height.add h)

theorem PlaneQ.rear (f : PlaneQ s p) (g : PlaneQ s q) (h : PlaneQ s r) (k : Q s t) :
    VecQ s (fun i => rear (p i) (q i) (r i) (t i)) :=
  (f.offset k).meet (g.offset k) h

theorem PlaneQ.pass (f : PlaneQ s p) (g : PlaneQ s q) (h : PlaneQ s r) (k : Q s t)
    (j : VecQ s u) :
    PlaneQ s (fun i => pass (p i) (q i) (r i) (t i) (u i)) :=
  h.normal.pencil (f.meet g h) (f.rear g h k) j

#print axioms VecQ.turn
#print axioms PlaneQ.pass
end PairedInteger
