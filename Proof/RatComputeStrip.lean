import RatComputeGeometry
import StripTransport

namespace PairedInteger
open Complexity FiniteDrawing.Compile.Serial SaddleMount ExplicitNormal EffectivePlane Strip

def columnCode (w : Column) := pairWords (vcode w.1) (pairWords (qcode w.2.1) (qcode w.2.2))

abbrev ColumnQ {X : Type} (s : X → Word) (a : X → Column) :=
  Computes s (fun i => columnCode (a i))

variable {X : Type} {s : X → Word} {a b : X → Plane} {p q : X → Column}
  {n : X → V} {t r : X → ℚ}

theorem ColumnQ.mk (v : VecQ s n) (f : Q s t) (g : Q s r) :
    ColumnQ s (fun i => (n i,t i,r i)) := v.pair (f.pair g)

theorem ColumnQ.vector (v : ColumnQ s p) : VecQ s (fun i => (p i).1) := v.fst

theorem ColumnQ.height (v : ColumnQ s p) : Q s (fun i => (p i).2.1) := v.snd.fst

theorem ColumnQ.weight (v : ColumnQ s p) : Q s (fun i => (p i).2.2) := v.snd.snd

theorem ColumnQ.add (f : ColumnQ s p) (g : ColumnQ s q) :
    ColumnQ s (fun i => p i + q i) :=
  ColumnQ.mk (f.vector.add g.vector) (f.height.add g.height) (f.weight.add g.weight)

theorem ColumnQ.smul (f : ColumnQ s p) (j : Q s t) :
    ColumnQ s (fun i => t i • p i) :=
  ColumnQ.mk (f.vector.smul j) (j.mul f.height) (j.mul f.weight)

theorem PlaneQ.col (f : PlaneQ s a) : ColumnQ s (fun i => Strip.col (a i)) :=
  ColumnQ.mk f.normal f.height (Q.const s 1)

theorem ColumnQ.plane (f : ColumnQ s p) : PlaneQ s (fun i => Strip.plane (p i)) :=
  PlaneQ.mk (f.vector.smul f.weight.inv) (f.weight.inv.mul f.height)

theorem PlaneQ.through (f : PlaneQ s a) (g : PlaneQ s b) (j : Q s t) :
    PlaneQ s (fun i => Strip.through (a i) (b i) (t i)) :=
  PlaneQ.mk ((f.normal.sub g.normal).smul j) (j.mul (f.height.sub g.height))

theorem PlaneQ.gap (f : PlaneQ s a) : Q s (fun i => Strip.gap (a i)) :=
  (Q.const s 1).sub (f.normal.dot f.normal)

theorem PlaneQ.eval (f : PlaneQ s a) (g : ColumnQ s p) :
    Q s (fun i => Strip.eval (a i) (p i)) :=
  g.weight.sub (g.vector.dot f.normal)

theorem PlaneQ.update (f : PlaneQ s a) (g : ColumnQ s p) :
    ColumnQ s (fun i => Strip.update (a i) (p i)) :=
  (g.smul f.gap.neg).add (f.col.smul ((Q.const s 2).mul (f.eval g)))

theorem PlaneQ.denom (f : PlaneQ s a) (g : PlaneQ s b) :
    Q s (fun i => Strip.denom (a i) (b i)) :=
  (f.update g.col).weight

theorem PlaneQ.move (f : PlaneQ s a) (g : PlaneQ s b) :
    PlaneQ s (fun i => Strip.move (a i) (b i)) :=
  (f.update g.col).plane

theorem strip_program : ∃ u : Word → Word, PolyTime u ∧
    ∀ c z : Plane, u (pairWords (planeCode c) (planeCode z)) = planeCode (Strip.move z c) := by
  let input := fun x : Plane × Plane => pairWords (planeCode x.1) (planeCode x.2)
  have l : PlaneQ input Prod.fst := (Computes.source input).fst
  have r : PlaneQ input Prod.snd := (Computes.source input).snd
  obtain ⟨u,t,h⟩ := r.move l
  exact ⟨u,t,fun c z => h (c,z)⟩

#print axioms strip_program
end PairedInteger
