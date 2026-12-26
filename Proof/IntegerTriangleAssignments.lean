import IntegerTriangleTips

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

open Clear.Order.Layout (spine upper extra)
open SaddleKin (Side)

def firstCover : Piece I → Bool
  | .inr (.inl (.bar _)) => false
  | .inr (.inr (.bar _)) => false
  | _ => true

abbrev Wall := Option (Outer I)

def owner : Wall I → Piece I
  | none => .inr (.inr (Page.endcap _))
  | some p => (part I p).2

def flip : Wall I → Bool
  | none => false
  | some p => switchSide I p

def mounted : Wall I → Bool
  | none => false
  | some p => (select I p).1

def endID : Wall I → Bool → Identifier I
  | none => bridgeIDs I
  | some p => rimIDs I p

def lastEnd (p : Wall I) := exchange (flip I p) (firstCover I (owner I p))

def older (p : Wall I) := endID I p (!(lastEnd I p))

theorem active (p : Wall I) : localStep I (owner I p) := by
  rcases p with _|(((i|j)|(i|j))|((i|(_|(_|_)))|(j|(_|_))))
  all_goals simp [owner,part,portR,portL,Cover.blades,localStep,Page.endcap,extra,spine,Clear.Order.Layout.upper]
  all_goals try split <;> simp
  intro e
  have z := congrArg (fun x => (Clear.Order.Layout.indices x).b) e
  simp only [Clear.Order.Layout.indices] at z
  omega

theorem turn_new {n : ℕ} (i : Fin (n+1)) :
    endpoint (Border.turn i) true = Node.ray i .hi := by
  apply Fin.ext
  rw [Node.ray_two]
  change (Border.turn i + 1).val = _
  rw [Fin.val_add_one]
  split
  next e =>
    have z := congrArg Fin.val e
    simp only [Border.turn,Fin.val_last] at z
    omega
  rfl

theorem wrap_new (n : ℕ) :
    endpoint (Fin.last (n+2)) false = Node.ray (Fin.last n) .hi := by
  apply Fin.ext
  rw [Node.ray_two]
  rfl

theorem left_index {n : ℕ} (i : Fin n ⊕ (Unit ⊕ Bool)) :
    let t : Tile .left n := match i with
      | .inl a => if a.val+1 = n then .lip rfl else .bar a
      | .inr (.inl _) => .lip rfl
      | .inr (.inr _) => extra .left n true
    let b := match i with
      | .inl a => decide (a.val+1 = n)
      | .inr (.inl _) => false
      | .inr (.inr u) => u
    (endpoint (Border.left i) b).val = Page.peak t := by
  rcases i with i|_|(_|_)
  · simp only
    by_cases z : i.val+1 = n
    · simp only [z,ite_true,decide_true,endpoint,Fin.val_add_one,Page.peak]
      split
      next e =>
        have a := congrArg Fin.val e
        simp only [Border.left,Border.odd,Fin.val_last] at a
        omega
      simp only [Border.left,Border.odd]
      omega
    simp [z,endpoint,Border.left,Border.odd,Page.peak]
  · rfl
  · rfl
  simp only [endpoint,ite_true,Fin.val_add_one,extra,Page.peak]
  split
  next e =>
    have a := congrArg Fin.val e
    simp only [Border.left,Fin.val_last] at a
    omega
  rfl

theorem right_tail {n : ℕ} {i j : Fin (n+1)} (h : i.val < n) (e : i.val+1 = j.val) :
    endpoint i true = j := by
  apply Fin.ext
  change (i+1).val = j.val
  rw [Fin.val_add_one,ite_eq_right (by intro u; rw [u,Fin.val_last] at h; omega)]
  exact e

theorem left_new (j : BorderL I) :
    endpoint (Border.left j) (lastEnd I (some (.inr (.inl j)))) =
    Node.array (left_size I) (portL I j).2 (mark (portL I j).2) := by
  apply Fin.ext
  rw [mark_value]
  have e := left_index j
  rcases j with i|_|(_|_)
  · by_cases z : i.val+1 = Fintype.card (A I)
    · simp only [lastEnd,flip,switchSide,owner,part,portL,ite_eq_left z,firstCover,exchange]
      simpa only [Bool.false_eq_true,ite_false,ite_eq_left z,decide_eq_true z] using e
    simp only [lastEnd,flip,switchSide,owner,part,portL,ite_eq_right z,firstCover,exchange]
    simpa only [Bool.false_eq_true,ite_false,ite_eq_right z,decide_eq_false z] using e
  all_goals exact e

theorem right_new (j : BorderR I) :
    endpoint (Border.right j) (lastEnd I (some (.inr (.inr j)))) =
    Node.array (right_size I) (portR I j) (mark (portR I j)) := by
  rcases j with i|(_|_)
  · apply Fin.ext
    rw [mark_value]
    rfl
  · apply right_tail (by simp [Border.right])
    rw [mark_value]
    rfl
  apply Fin.ext
  rw [mark_value]
  rfl

theorem bridge_new {n : ℕ} (h : 0 < n) :
    endpoint (Border.bridge n) true =
    Node.array h (Page.endcap n) (mark (Page.endcap n)) := by
  apply right_tail (by simp [Border.bridge])
  rw [mark_value]
  rfl

theorem newest (p : Wall I) : endID I p (lastEnd I p) = pick I (owner I p) := by
  rcases p with _|(((⟨i,j⟩|⟨i,j⟩)|(i|j))|(a|b))
  · exact congrArg (rightID I) (bridge_new (right_size I))
  · simp only [endID,rimIDs,lastEnd,flip,switchSide,owner,firstCover,part,Cover.blades,
      pick,pieceIDs,slot,Function.comp_apply,exchange,Bool.false_eq_true,ite_false]
    apply congrArg (rowID I i)
    exact turn_new j
  · simp only [endID,rimIDs,lastEnd,flip,switchSide,owner,firstCover,part,Cover.blades,
      pick,pieceIDs,slot,Function.comp_apply,exchange,Bool.false_eq_true,ite_false]
    apply congrArg (colID I i)
    exact turn_new j
  · simp only [endID,rimIDs,lastEnd,flip,switchSide,owner,firstCover,part,Cover.blades,
      pick,pieceIDs,slot,Function.comp_apply,exchange,ite_true,Bool.not_true]
    apply congrArg (rowID I i)
    exact wrap_new (rowTurns i)
  · simp only [endID,rimIDs,lastEnd,flip,switchSide,owner,firstCover,part,Cover.blades,
      pick,pieceIDs,slot,Function.comp_apply,exchange,ite_true,Bool.not_true]
    apply congrArg (colID I j)
    exact wrap_new (colTurns j)
  · exact congrArg (leftID I) (left_new I a)
  exact congrArg (rightID I) (right_new I b)

#print axioms newest

theorem old_new (p : Wall I) :
    let t := owner I p
    let i := tag I t
    let P := half I
    i ≠ P.root ∧ pick I t = P.tip i ∧
    pick I t ∉ P.corners (P.parent i) ∧
    older I p ∈ P.corners i ∩ P.corners (P.parent i) := by
  intro t i P
  obtain ⟨nr,s,g⟩ := fresh I t (active I p)
  have seen (b) : endID I p b ∈ P.corners i := by
    change _ ∈ ids I (tag I (owner I p))
    cases p with
    | none =>
      have o := on_bridge I b
      rw [rear_name] at o
      exact o
    | some p => exact on_rim I p b
  have inj : Function.Injective (endID I p) := by
    cases p
    · exact bridgeIDs_inj I
    exact rimIDs_inj I _
  have h : older I p ≠ pick I t := by
    rw [show pick I t = _ from (newest I p).symm]
    exact inj.ne (by cases lastEnd I p <;> decide)
  exact ⟨nr,s,g,seen _,P.old _ nr _ (seen _) (h.trans_eq s)⟩

#print axioms old_new

end TriangleTree.Book.Jacket.Repaired
end
