import HingeTime
import ClearWriter
import LiteralMembership
import DevelopQuery

namespace PairedInteger
open Complexity ConvexUnfolding ExplicitFile
open SaddleMount ExplicitNormal EffectivePlane Develop
open FiniteDrawing.Binary (pack)
open FiniteDrawing.Compile.Serial (Computes)
open ContinuousBlooming.Drawings
open SaddleShell (ContactPolicy)

def panelCode (r : Panel) := pairWords (pack vcode r.corners) (traceCode r.path)
def panelsCode := pack panelCode
def description (o : V) (rs : List Panel) := pairWords (vcode o) (panelsCode rs)

variable {X : Type} {s : X → Word} {r : X → Panel} {rs : X → List Panel} {o : X → V}

theorem row_time (origin : VecQ s o) (input : Computes s (fun x => panelCode (r x))) :
    Computes s (fun x => rows (Develop.row (o x) (r x))) := by
  let t := under s vcode
  have fs : Computes s (fun x => pack vcode (r x).corners) := input.fst
  have es : Computes s (fun x => traceCode (r x).path) := input.snd
  have pt : VecQ t (fun y => y.2) := Computes.inner s (fun _ => vcode)
  have root : VecQ t (fun y => o y.1) := origin.weaken (fun _ => vcode)
  have path : Computes t (fun y => traceCode (r y.1).path) := es.weaken (fun _ => vcode)
  have dst := pt.place path root
  exact mapLists (s:=s) (l:=fun x => (r x).corners) (f:=vcode) (g:=ecode)
    (fun x p => (p, Develop.place (o x) (r x).path p)) fs (pt.pair dst)

theorem panels_time (origin : VecQ s o) (input : Computes s (fun x => panelsCode (rs x))) :
    Computes s (fun x => PairedInteger.mesh (Develop.mesh (o x) (rs x))) := by
  have a : VecQ (under s panelCode) (fun y => o y.1) := origin.weaken (fun _ => panelCode)
  have b : Computes (under s panelCode) (fun y => panelCode y.2) :=
    Computes.inner s (fun _ => panelCode)
  exact mapLists (s:=s) (l:=rs) (f:=panelCode) (g:=rows)
    (fun x => Develop.row (o x)) input (row_time (r:=fun y => y.2) a b)

theorem integer_time (origin : VecQ s o) (input : Computes s (fun x => panelsCode (rs x))) :
    Computes s (fun x => Develop.word (o x) (rs x)) :=
  clear_mesh (m:=fun x => Develop.mesh (o x) (rs x)) (panels_time origin input)

theorem rational_iff (m : Mesh) (r : ContactPolicy) (b : Bool) :
    Integer.language r b (FiniteDrawing.Binary.code (make m)) ↔ feasible (meshData m) r b := by
  rw [Integer.make_iff,blooms_iff,integer_iff]

theorem panel_compiler :
    ∃ u : Word → Word, PolyTime u ∧ ∀ o : V, ∀ rs : List Panel,
      u (description o rs) = Integer.code (Integer.ofMesh (Develop.mesh o rs)) ∧
      ∀ r : ContactPolicy, ∀ b : Bool, Integer.language r b (u (description o rs)) ↔
        feasible (meshData (Develop.mesh o rs)) r b := by
  let a := fun y : V × List Panel => description y.1 y.2
  have x : VecQ a (fun y => y.1) := (Computes.source a).fst
  have y : Computes a (fun y => panelsCode y.2) := (Computes.source a).snd
  obtain ⟨u,p,e⟩ := integer_time (rs:=fun y => y.2) x y
  refine ⟨u,p,fun o rs => ?_⟩
  have h : u (description o rs) = Develop.word o rs := e (o,rs)
  rw [h,Integer.code_ofMesh]
  exact ⟨rfl,rational_iff _⟩

#print axioms panel_compiler
end PairedInteger
