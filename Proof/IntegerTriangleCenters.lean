import IntegerTriangleLimit
import SolverFanBallMarks
import SolverFanMeshGeneral

noncomputable section
namespace TriangleTree.Book.Jacket.Repaired
open Set Relation Growth Growth.Cover Output Casing
open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open Comparisons Comparisons.Wing FanSample
open Clear.Order.Layout (Tile)
open Blade.Joint (Corner)
open scoped Classical
set_option maxHeartbeats 390000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 100000

variable {k : ℕ} (I : SingleCut.Instance k)

open SaddleMount SaddleMount.ExplicitNormal SaddleMount.EffectivePlane
open SaddleMount.TrianglePair SaddleMount.TrianglePair.Approx
open TriangleTree.Deform Filter Topology
open Clear.Order.Layout (spine)

def lowID := (axisLo I).2
def highID := (axisHi I).2
def westID := (westApex I).2
def eastID := (eastApex I).2

theorem cardinal :
    lowID I ≠ highID I ∧ westID I ≠ highID I ∧ eastID I ≠ highID I ∧
    westID I ≠ lowID I ∧ eastID I ≠ lowID I ∧ eastID I ≠ westID I := by
  obtain ⟨a,b,c,d,e,f⟩ := four I
  exact ⟨fun x => a (Prod.ext rfl x),fun x => c (Prod.ext rfl x),
    fun x => b (Prod.ext rfl x),fun x => e (Prod.ext rfl x),
    fun x => d (Prod.ext rfl x),fun x => f (Prod.ext rfl x.symm)⟩

theorem left_labels : ids I (center I false) = {lowID I,highID I,westID I} := by
  let n := Fintype.card (A I)
  let t : Piece I := .inr (.inl (Clear.Order.Layout.spine .left _))
  have a : firstID I t = westID I :=
    congrArg (leftID I) (Fin.ext (Fill.index_value (show 0 ≤ 2*n+3 by omega)))
  have b : secondID I t = lowID I := by
    rw [lowID,axisLo_left,secondID,ite_eq_left (show slot I t = .hi from rfl)]
    exact congrArg (leftID I) (Fin.ext (Fill.index_value (show 2*n+1 ≤ 2*n+3 by omega)))
  have c : pick I t = highID I := by
    rw [highID,axisHi_left]
    exact congrArg (leftID I) (Fin.ext (Fill.index_value (show 2*n+2 ≤ 2*n+3 by omega)))
  change ids I (tag I t) = _
  rw [(card I t).2.2.2,a,b,c]
  ext i
  simp only [mem_insert_iff,mem_singleton_iff]
  tauto

theorem right_labels : ids I (center I true) = {lowID I,highID I,eastID I} := by
  let n := Fintype.card (B I)
  let t : Piece I := .inr (.inr (Clear.Order.Layout.spine .right _))
  have a : firstID I t = eastID I :=
    congrArg (rightID I) (Fin.ext (Fill.index_value (show 0 ≤ 2*n+3 by omega)))
  have b : secondID I t = highID I := by
    rw [secondID,ite_eq_left (show slot I t = .hi from rfl)]
    exact congrArg (rightID I) (Fin.ext (Fill.index_value (show 2*n ≤ 2*n+3 by omega)))
  have c : pick I t = lowID I :=
    congrArg (rightID I) (Fin.ext (Fill.index_value (show 2*n+1 ≤ 2*n+3 by omega)))
  change ids I (tag I t) = _
  rw [(card I t).2.2.2,a,b,c]
  ext i
  simp only [mem_insert_iff,mem_singleton_iff]
  tauto

theorem forbidden (b : Bool) (t : Piece I) (h : tag I t = center I b) : ¬localStep I t := by
  have e := (centers I _).mpr ⟨b,h⟩
  rw [remaining_iff,show piece I (tag I t) = t from (numbering I).right_inv _] at e
  exact e

theorem centered {P : Points I} {a b x w n m : V} (p : Caps a b x w)
    (l : SaddleMount.TrianglePair.Face a b x n) (r : SaddleMount.TrianglePair.Face a b w m)
    (v : p.Valid) (fa : P (false,lowID I) = a) (fb : P (false,highID I) = b)
    (fx : P (false,westID I) = x) (fw : P (false,eastID I) = w)
    (rc : P (true,lowID I) = p.c) (rd : P (true,highID I) = p.d)
    (ry : P (true,westID I) = p.y) (rz : P (true,eastID I) = p.z) :
    ∀ d, Record I P (center I d) := by
  have aa : twins I P (lowID I) := twins_of I (b:=false) (n:=p.ac) (by
    simp only [Bool.not_false,fa,rc]; exact v.left)
  have bb : twins I P (highID I) := twins_of I (b:=false) (n:=p.bd) (by
    simp only [Bool.not_false,fb,rd]; exact v.right)
  have xx : twins I P (westID I) := twins_of I (b:=false) (n:=p.xy) (by
    simp only [Bool.not_false,fx,ry]; exact v.xy)
  have ww : twins I P (eastID I) := twins_of I (b:=false) (n:=p.wz) (by
    simp only [Bool.not_false,fw,rz]; exact v.wz)
  intro d
  refine ⟨?_,?_,fun t u h => (forbidden I d t u h).elim⟩
  · intro e
    cases d
    · rw [left_labels]
      cases e
      · apply triangle_plane (n:=n)
        rw [fa,fb,fx]
        exact l
      apply triangle_plane (n:=p.cdy)
      rw [rc,rd,ry]
      exact v.first
    rw [right_labels]
    cases e
    · apply triangle_plane (n:=m)
      rw [fa,fb,fw]
      exact r
    apply triangle_plane (n:=p.cdz)
    rw [rc,rd,rz]
    exact v.second
  cases d
  · rw [left_labels]
    rintro _ (rfl|rfl|rfl) <;> assumption
  rw [right_labels]
  rintro _ (rfl|rfl|rfl) <;> assumption

#print axioms centered

end TriangleTree.Book.Jacket.Repaired
end
