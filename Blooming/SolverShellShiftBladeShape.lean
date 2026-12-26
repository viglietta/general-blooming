import SolverShellShiftBladeLookup
import SolverShellShiftCatalogData

noncomputable section
namespace FreeNet.Distributed.Twelve.ShellScale.Code.BladeData
open Complexity
open FiniteDrawing.Compile.Serial (Computes)
open scoped Classical
set_option maxHeartbeats 350000

variable {Ω : Type} {s : Ω → Word} {r : Ω → ℝ} {J : Ω → Type} {D : ∀ x, Strip (r x) (J x)}
    [∀ x, Serial.Layout (J x)] [∀ x, SerialTag (J x)]
    {u : ∀ x, Strip.Tap (J x)} {b : Ω → Bool} (a : BladeData s D)

include a

theorem atJoint (w : Computes s (fun x => [b x])) :
    PointData s (fun x => (D x).location (.inl (b x))) := by
  have h := (Scalar.one s).div (Scalar.numeral s 2)
  exact PointData.branch (Flag.bit w) (StripData.joint (D:=D) a.rail h.neg)
    (StripData.joint (D:=D) a.rail h)

variable [∀ x, Fintype (J x)]
theorem kept (p : Computes s (fun x => Serial.code (u x))) :
    Flag s (fun x => (D x).kept (u x)) := by
  let c := Serial.labels (fun x => J x × Bool)
  apply Flag.sumCases (A:=fun _ => Bool) (B:=fun x => J x × Bool) (v:=u) p
    (fun x z => (D x).kept z)
  · exact Flag.yes _
  have d : Computes (Computes.extend s c)
      (fun y => pairWords (Serial.code y.2.1) [y.2.2]) := Computes.inner s c
  exact (a.lift Sigma.fst (Computes.outer s c)).keep
    (j:=fun y => y.2.1) (c:=fun y => y.2.2) d.fst d.snd

theorem location (p : Computes s (fun x => Serial.code (u x))) :
    PointData s (fun x => (D x).location (u x)) := by
  let b := Serial.labels (fun _ : Ω => Bool)
  let c := Serial.labels (fun x => J x × Bool)
  apply PointData.sumCases (A:=fun _ => Bool) (B:=fun x => J x × Bool) (v:=u) p
    (fun x z => (D x).location z)
  · exact (a.lift Sigma.fst (Computes.outer s b)).atJoint (b:=fun y => y.2)
      (Computes.inner s b)
  have d : Computes (Computes.extend s c)
      (fun y => pairWords (Serial.code y.2.1) [y.2.2]) := Computes.inner s c
  exact (a.lift Sigma.fst (Computes.outer s c)).sampleAt
    (j:=fun y => y.2.1) (c:=fun y => y.2.2) d.fst d.snd

theorem catalog : CatalogData s (fun x => (D x).catalog) :=
  ⟨(Serial.Listed.bool s).sum (a.ls.prod (Serial.Listed.bool s)),
    fun f g u p => (a.lift f g).kept (u:=u) p,
    fun f g u p => (a.lift f g).location (u:=u) p,
    fun f g u v p q => (a.lift f g).prior (u:=u) (v:=v) p q⟩

theorem shape : ShapeData s (fun x => (D x).sampledPolygon.poly)
    (fun x => (D x).sampledPolygon.edge) := a.catalog.shape

#print axioms shape
end FreeNet.Distributed.Twelve.ShellScale.Code.BladeData
