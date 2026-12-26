import StripPositivePin

noncomputable section
namespace PairedInteger.Strip.Topology
open FreeNet.Distributed FreeNet.Distributed.Twelve
open FreeNet.Distributed.Twelve.ShellScale.Schedule (build)
open FreeNet.Distributed.DividerSpine (Chain Cuts before)
open SaddleMount.EffectivePlane (Plane R lift inner lift_dot cross residual)
open SaddleMount.ExplicitNormal (dot dot_comm dot_sub dot_scale)
open SaddleMount.Strip (value value_smul)
open SaddleMount.Strip.Source (explicit_scale wire radial radial_spec sourceRadius tangentPlane)
open SaddleMount.Strip.Source.Station (Chart cutRaw supportRaw_eq)
open scoped Classical
set_option maxHeartbeats 460000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 100000
variable {m : ℕ} {J : SingleCut.Instance m}
open FreeNet.Distributed.Twelve.ShellScale.Code (tileView)
open FreeNet.Distributed.DividerSpine (index index_before)
open SaddleMount.Strip.Source.Order (divider row_mark col_mark canonical)
open SaddleMount.Strip.Source.Station (sign)
variable (J)

def pinRaw (d : Bool) (i : Fin (groups J)) :=
  cutRaw (radial (wire J)) d (divider d (Twelve.size J) i.val)

theorem pin_axis (j : ℕ) (d : Bool) (i : Fin (groups J)) :
    series J j d i = tangentPlane (originPlane J j) (pinRaw J d i) (accuracy J j) := rfl

theorem datum_left : Chart (radial (wire J)) false (explicit_scale J).leftChain := by
  constructor
  · rw [radial_spec]; rfl
  · rw [radial_spec,show (sign false:ℝ) = 1 by simp [sign]]; rfl

theorem datum_right : Chart (radial (wire J)) true (explicit_scale J).rightChain := by
  constructor
  · rw [radial_spec]; rfl
  · rw [radial_spec,show (sign true:ℝ) = -1 by simp [sign]]; rfl

theorem pin_ne (d : Bool) (i : Fin (groups J)) :
    (pinRaw J d i).1 ≠ 0 ∧ dot (datum J).1 (pinRaw J d i).1 = 0 := by
  cases d
  · exact cutter (datum_left J) _
  exact cutter (datum_right J) _

theorem pin_placement {d : Bool} {s : ℚ} {C : Chain} {q : ℕ} {p : Vec} {z : SaddlePolygon.Point}
    {t : DividerTree.Support q} (h : Chart s d C) (A : Cuts C q)
    (u : lift p = SaddleKin.coords (C.onto s z))
    (w : A.layer (index d t) (if d then z.2 else z.1) (if d then z.1 else z.2)) (i : Fin q) :
    (t = before d i → value p (cutRaw s d (A.mark i)) ≤ 0) ∧
    (t = some (d,i) → 0 ≤ value p (cutRaw s d (A.mark i))) := by
  have a : (value p (cutRaw s d (A.mark i)):ℝ) =
      A.gap i (if d then z.2 else z.1) (if d then z.1 else z.2) := by
    rw [←Seam.residual_point, u,cutter_gap h]
    cases d <;> rfl
  constructor
  · rintro rfl
    rw [index_before] at w
    exact_mod_cast (a.trans_le (w.2 i le_rfl))
  rintro rfl
  simp only [DividerSpine.index,↓reduceIte] at w
  exact_mod_cast ((w.1 i (Nat.lt_succ_self _)).trans_eq a.symm)

theorem inside_support {r D : ℝ} (Z : Scheme J) (S : Scale J r D)
    (q : Blade J → ℝ) (t : DividerTree.Support (groups J)) (k : ℕ) :
    (tileView Z S q (.inl t)).atNum k ∈ Z.support S t := by
  let W := tileView Z S q (.inl t)
  exact W.P.mem (W.P.labels W.i (W.select k))

attribute [local irreducible] label view ShellScale.Code.View.atNum

theorem pin_sign (d : Bool) (i : Fin (groups J)) (t : DividerTree.Support (groups J)) (k : ℕ) :
    (t = before d i → value (label J (.inl t) k) (pinRaw J d i) ≤ 0) ∧
    (t = some (d,i) → 0 ≤ value (label J (.inl t) k) (pinRaw J d i)) := by
  let S := explicit_scale J
  let Z := build J
  let z := (view J (.inl t)).atNum k
  have u : z ∈ Z.support S t := by
    unfold z view
    exact inside_support J Z S (initial J) t k
  have w : lift (label J (.inl t) k) =
      SaddleKin.coords (S.leftChain.onto (radial (wire J)) z) := by
    rw [radial_spec];exact label_spec J (.inl t) k
  cases d
  · have a := row_mark (build J) i
    rw [SaddleMount.Strip.Source.Order.canonical J] at a
    rw [pinRaw,←a]
    exact pin_placement (datum_left J) (Z.rowCuts S) (t:=t) w u.2.1 i
  have a := col_mark (build J) i
  rw [SaddleMount.Strip.Source.Order.canonical J] at a
  rw [pinRaw,←a]
  exact pin_placement (datum_right J) (Z.colCuts S) (t:=t) (z:=z) w u.2.2 i

#print axioms pin_sign
end PairedInteger.Strip.Topology
