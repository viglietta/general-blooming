import StripShell
import StripTimePath
import GridFloor

namespace PairedInteger
open Complexity ConvexUnfolding SaddleMount ExplicitNormal EffectivePlane Strip
open FiniteDrawing.Binary (pack)
open FiniteDrawing.Compile.Serial (Computes)

variable {X : Type} {s : X → Word} {n : X → ℕ} {a b : X → Plane}
  {z : X → V} {r : X → ℚ} {l : X → List Plane}

theorem Tally.stripParameter (h : Tally s n) : Q s (fun i => Strip.parameter (n i)) :=
  (((Tally.const s 10).mul h).add (Tally.const s 3)).binaryPower

theorem Q.stripSpan (h : Q s r) : Q s (fun i => Strip.span (r i)) :=
  ((Q.const s 2).mul h).div ((h.pow 2).sub (Q.const s 1))

theorem PlaneQ.stripEdge (p : PlaneQ s a) (v : VecQ s z) :
    PlaneQ s (fun i => Strip.edge (a i) (z i)) :=
  PlaneQ.mk (((p.normal.sub (VecQ.const s Strip.vertical))).reflect
    ((VecQ.mk v.x v.y (Q.const s 0)).free)) v.z

theorem PlaneQ.stripFresh (p : PlaneQ s a) (q : PlaneQ s b) (h : Q s r) :
    PlaneQ s (fun i => Strip.fresh (r i) (a i) (b i)) := by
  have u := ((h.pow 2).sub (Q.const s 1)).div ((h.pow 2).add (Q.const s 1))
  have v := ((Q.const s 2).mul h).div ((h.pow 2).add (Q.const s 1))
  exact PlaneQ.mk ((p.normal.smul u).add (q.normal.smul v))
    ((u.mul p.height).add (v.mul q.height))

theorem PlaneQ.stripFromEdge (p : PlaneQ s a) (v : VecQ s z) (k : Tally s n)
    (items : Computes s (fun x => pack planeCode (l x))) :
    PlaneQ s (fun x => Strip.path (l x) (a x)
      (Strip.fresh (Strip.parameter (n x)) (a x) (Strip.edge (a x) (z x)))) :=
  p.path (p.stripFresh (p.stripEdge v) k.stripParameter) items

def stripInput (x : (Plane × V) × ℕ × List Plane) :=
  pairWords (pairWords (planeCode x.1.1) (vcode x.1.2))
    (pairWords (Bridge.Emit.ones x.2.1) (pack planeCode x.2.2))

theorem strip_shell_program :
    ∃ u : Word → Word, PolyTime u ∧ ∀ (a : Plane) (z : V) (n : ℕ) (bs : List Plane),
      u (stripInput ((a,z),n,bs)) =
        pairWords (qcode (span (parameter n)^2))
          (planeCode (path bs a (fresh (parameter n) a (edge a z)))) := by
  have p : PlaneQ stripInput (fun y => y.1.1) := (Computes.source stripInput).fst.fst
  have v : VecQ stripInput (fun y => y.1.2) := (Computes.source stripInput).fst.snd
  have k : Tally stripInput (fun y => y.2.1) := (Computes.source stripInput).snd.fst
  have l : Computes stripInput (fun y => pack planeCode y.2.2) := (Computes.source stripInput).snd.snd
  obtain ⟨u,t,h⟩ := (k.stripParameter.stripSpan.pow 2).pair
    (p.stripFromEdge v k (l:=fun y => y.2.2) l)
  exact ⟨u,t,fun a z n bs => h ((a,z),n,bs)⟩

#print axioms strip_shell_program

end PairedInteger
