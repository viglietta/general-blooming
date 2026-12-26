import SolverPairedHingeBase

noncomputable section
namespace FreeNet.Distributed.Twelve.ShellScale.Code.Paired.Hinge
open SaddleKin Matched
open DividerSpine (Sheet before)
open Scheme.Joints (parentEdge childEdge)
set_option maxHeartbeats 350000
set_option synthInstance.maxSize 512

variable {n : ℕ} {I : SingleCut.Instance n} {r D : ℝ}
  (Z : Scheme I) (S : Scale I r D)

def sourcePt (s : Bool) (k : Fin (groups I)) :=
  if s then (Z.colCuts S).endPoint true k else (Z.rowCuts S).beginPoint false k

def targetPt (s : Bool) (k : Fin (groups I)) :=
  if s then (Z.colCuts S).beginPoint true k else (Z.rowCuts S).endPoint false k

def place (q : SaddlePolygon.Point) := coords (S.leftChain.onto r q)

theorem ordered (s : Bool) (k : Fin (groups I)) :
    Z.weld S (.inl (some (s,k))) =
      bar (place S (sourcePt Z S s k)) (place S (targetPt Z S s k)) := by
  change Z.barAt S s k = _
  cases s
  · simp only [Scheme.barAt,sourcePt,targetPt,place,Bool.false_eq_true,ite_false]
  · simp only [Scheme.barAt,sourcePt,targetPt,place,ite_true]
    exact rev _ _

theorem base_read (p : DividerTree.Support (groups I))
    (i : (Z.baseSheet S p).outline.Vertex) {u v : SaddlePolygon.Point}
    (e : i.val = u) (d : ((Z.baseSheet S p).outline.next i).val = v) :
    (Z.base S p).foot ((Z.baseSheet S p).number i) = bar (place S u) (place S v) := by
  have w := bar_read (Z.baseSheet S p) i
  rw [e,d,Z.base_map,Z.base_map] at w
  exact w

variable (s : Bool) (k : Fin (groups I))
    (h : Z.link (.inl (before s k)) (.inl (some (s,k))))

theorem parentCut (i : (Z.baseSheet S (before s k)).outline.Vertex)
    (e : i.val = sourcePt Z S s k)
    (d : ((Z.baseSheet S (before s k)).outline.next i).val = targetPt Z S s k) :
    parentEdge Z S h = (Z.baseSheet S (before s k)).number i :=
  parent Z S h (k:=(Z.baseSheet S (before s k)).number i)
    ((base_read Z S (before s k) i e d).trans (ordered Z S s k).symm)

theorem childCut (i : (Z.baseSheet S (some (s,k))).outline.Vertex)
    (e : i.val = targetPt Z S s k)
    (d : ((Z.baseSheet S (some (s,k))).outline.next i).val = sourcePt Z S s k) :
    childEdge Z S h = (Z.baseSheet S (some (s,k))).number i :=
  child Z S h (k:=(Z.baseSheet S (some (s,k))).number i)
    ((base_read Z S (some (s,k)) i e d).trans ((rev _ _).trans (ordered Z S s k).symm))

#print axioms parentCut
#print axioms childCut
end FreeNet.Distributed.Twelve.ShellScale.Code.Paired.Hinge
