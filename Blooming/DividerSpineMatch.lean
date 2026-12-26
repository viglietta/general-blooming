import DividerSpineTile

noncomputable section
namespace FreeNet.Distributed.Twelve
open SaddleKin SaddlePolygon
open SaddleShell (mix3 UnitRange)
open SaddleShell.DividerMotion (Original)
open scoped Classical
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 512

namespace Matched
abbrev Pt := SaddleShell.Point

def bar (a b : Pt) : Set Pt := {X | ∃ t ∈ UnitRange, mix3 a b t = X}

theorem rev (a b : Pt) : bar a b = bar b a := by
  have go (u v : Pt) : bar u v ⊆ bar v u := by
    rintro _ ⟨t,h,rfl⟩
    refine ⟨1-t,⟨by linarith only [h.2],by linarith only [h.1]⟩,?_⟩
    ext <;> simp only [mix3] <;> ring
  exact Set.Subset.antisymm (go _ _) (go _ _)

theorem edge (A : DividerSpine.Sheet) {u v : Point} (e : DividerSpine.Consecutive A.outline u v) :
    ∃ i : A.original.Edge, A.original.foot i = bar (A.world u) (A.world v) := by
  obtain ⟨i,h⟩ := A.side e
  exact ⟨i,Set.ext h⟩
end Matched

namespace Scheme
open Matched
variable {n : ℕ} {I : SingleCut.Instance n} {r D : ℝ}
    (Z : Scheme I) (S : Scale I r D) (q : Blade I → ℝ)

def barAt (s : Bool) (i : Fin (groups I)) :=
  let a := if s then (Z.colCuts S).beginPoint true i else (Z.rowCuts S).beginPoint false i
  let b := if s then (Z.colCuts S).endPoint true i else (Z.rowCuts S).endPoint false i
  bar (coords (S.leftChain.onto r a)) (coords (S.leftChain.onto r b))

def bindAt (b : Blade I) :=
  let f := Sum.elim (Z.rowPoint S) (Z.colPoint S) b
  bar (coords (S.leftChain.onto r (f (1/2)))) (coords (S.leftChain.onto r (f (-(1/2)))))

def weld : Tile I → Set Pt
  | .inl none => ∅
  | .inl (some (s,i)) => Z.barAt S s i
  | .inr b => Z.bindAt S b

theorem base_match (s : Bool) (i : Fin (groups I)) :
    let A := Z.base S (DividerSpine.before s i)
    let B := Z.base S (some (s,i))
    (∃ e, A.foot e = Z.barAt S s i) ∧ (∃ e, B.foot e = Z.barAt S s i) := by
  dsimp only
  cases s
  · have h := DividerSpine.left_seam (Z.rowCuts S) (Z.colCuts S) i
      (Z.baseSheet S _).outline (Z.baseSheet S _).outline
    obtain ⟨a,ha⟩ := edge (Z.baseSheet S _) h.1
    obtain ⟨b,hb⟩ := edge (Z.baseSheet S _) h.2
    rw [Z.base_map,Z.base_map] at ha hb
    simp only [barAt,Bool.false_eq_true,ite_false,ite_true,base]
    exact ⟨⟨a,ha⟩,b,hb.trans (rev _ _)⟩
  · have h := DividerSpine.right_seam (Z.rowCuts S) (Z.colCuts S) S.width_eq i
      (Z.baseSheet S _).outline (Z.baseSheet S _).outline
    obtain ⟨a,ha⟩ := edge (Z.baseSheet S _) h.1
    obtain ⟨b,hb⟩ := edge (Z.baseSheet S _) h.2
    rw [Z.base_map,Z.base_map] at ha hb
    simp only [barAt,Bool.false_eq_true,ite_false,ite_true,base]
    exact ⟨⟨a,ha.trans (rev _ _)⟩,b,hb⟩

theorem attach_match (b : Blade I) :
    ∃ e, (Z.base S (Z.D.mount b)).foot e = Z.bindAt S b := by
  rcases b with l|k
  · let A := Z.baseSheet S (Z.D.mount (.inl l))
    have h : DividerSpine.Consecutive A.outline (Z.rowPoint S l (1/2)) (Z.rowPoint S l (-(1/2))) := by
      simp only [rowPoint,DividerSpine.Chain.joint_lo,DividerSpine.Chain.joint_hi]
      exact Z.row_consecutive S l A.outline
    obtain ⟨e,he⟩ := edge A h
    unfold A at he
    rw [Z.base_map,Z.base_map] at he
    exact ⟨e,he⟩
  · let A := Z.baseSheet S (Z.D.mount (.inr k))
    have h : DividerSpine.Consecutive A.outline (Z.colPoint S k (-(1/2))) (Z.colPoint S k (1/2)) := by
      simp only [colPoint,DividerSpine.Chain.joint_lo,DividerSpine.Chain.joint_hi]
      exact Z.col_consecutive S k A.outline
    obtain ⟨e,he⟩ := edge A h
    unfold A at he
    rw [Z.base_map,Z.base_map] at he
    exact ⟨e,he.trans (rev _ _)⟩

theorem leaf_match (b : Blade I) :
    ∃ e, (Z.panelAt S q (.inr b)).foot e = Z.bindAt S b := by
  rcases b with l|k
  · let A := Z.sheet S q (.inr (.inl l))
    let T := (Z.board S).leftStrip l
    let E := (Z.board S).bladeL l
    have h : DividerSpine.Consecutive A.outline (T.joint (1/2)) (T.joint (-(1/2))) :=
      ⟨E.edge,E.left,E.right⟩
    obtain ⟨e,he⟩ := edge A h
    have w (s : ℝ) : A.world (T.joint s) = coords (S.leftChain.onto r (Z.rowPoint S l s)) :=
      (Z.world_eq S q _ _).trans (congrArg coords (Z.row_lift S l _ s))
    rw [w,w] at he
    exact ⟨e,he⟩
  · let A := Z.sheet S q (.inr (.inr k))
    let T := (Z.board S).rightStrip k
    let E := (Z.board S).bladeR k
    have h : DividerSpine.Consecutive A.outline (T.joint (1/2)) (T.joint (-(1/2))) :=
      ⟨E.edge,E.left,E.right⟩
    obtain ⟨e,he⟩ := edge A h
    have w (s : ℝ) : A.world (T.joint s) = coords (S.leftChain.onto r (Z.colPoint S k s)) :=
      (Z.world_eq S q _ _).trans (congrArg coords (Z.col_lift S k _ s))
    rw [w,w] at he
    exact ⟨e,he⟩

theorem matched {i j : Tile I} (h : Z.link i j) :
    (∃ e, (Z.panelAt S q i).foot e = Z.weld S j) ∧
    (∃ e, (Z.panelAt S q j).foot e = Z.weld S j) := by
  rcases i with p|p <;> rcases j with t|b
  · obtain ⟨s,a,rfl,rfl⟩ := h
    exact Z.base_match S s a
  · change p = Z.D.mount b at h
    rw [h]
    exact ⟨Z.attach_match S b,Z.leaf_match S q b⟩
  · exact False.elim h
  · exact False.elim h

#print axioms matched
end Scheme
end FreeNet.Distributed.Twelve
