import StripNominalIncidence

noncomputable section
namespace PairedInteger.Strip
open FreeNet.Distributed FreeNet.Distributed.Twelve
open FreeNet.Distributed.Twelve.ShellScale.Code FreeNet.Distributed.Twelve.ShellScale.Schedule
open SaddleMount.Strip.Source (explicit_scale)
open SaddleMount.EffectivePlane (lift R)
open scoped Classical
set_option maxHeartbeats 300000
set_option synthInstance.maxSize 512

open SaddlePolygon SaddlePolygon.Boundary

theorem other_turn (W : View) {k : ℕ} (lo : 2 ≤ k) (hi : k < W.size) :
    W.atNum k ∈ W.K ∧
    turn W.i.val (W.P.next W.i).val (W.atNum k) ≠ 0 := by
  let j : W.P.Index W.i := ⟨k,hi⟩
  let v := W.P.labels W.i j
  have e : W.atNum k = v.val := at_val W j
  have p : v ≠ W.i := by
    intro h
    have a := (W.P.labels W.i).injective (h.trans (W.P.labels_zero W.i).symm)
    exact (show k ≠ 0 by omega) (congrArg Fin.val a)
  have q : v ≠ W.P.next W.i := by
    intro h
    have a := W.P.labels_next W.i 0
    rw [zero_add,W.P.labels_zero] at a
    have b := (W.P.labels W.i).injective (h.trans a.symm)
    have y : (1 : W.P.Index W.i).val = 1 % W.size := rfl
    have w : k = 1 := (congrArg Fin.val b).trans (y.trans (Nat.mod_eq_of_lt (by omega)))
    omega
  rw [e]
  refine ⟨?_,W.P.general W.i.property (W.P.next W.i).property v.property
    (fun h => (W.P.edge_next W.i).diff (Subtype.ext h)) (fun h => p (Subtype.ext h.symm))
    (fun h => q (Subtype.ext h.symm))⟩
  have m : v.val ∈ convexHull ℝ (W.P.verts : Set Point) := subset_convexHull ℝ _ v.property
  rwa [W.P.hull] at m

open SaddleMount.GuardChord

theorem clear_depth {r q : ℝ} {d : SaddleKin.Side} {A : Rail r} (H : Front.Sound d A)
    {x : Point} (hx : x ∈ Front.Panel A) (small : 2*|q| ≤ r^10)
    (a b : ℝ) (off : turn (attachment r A.s A.I A.A a)
      (attachment r A.s A.I A.A b) x ≠ 0) :
    0 < Front.depth r (Front.move d A q x) := by
  obtain ⟨l,u⟩ := H.interval small
  rcases H.root_clear hx l u with h|⟨t,_,e⟩
  · exact h
  have f : Front.depth r (Front.move d A q x) = 0 := e.symm ▸ Front.hinge_q d A t
  have y : d.X (Front.move d A q x) ≤ SaddleKin.line A.I A.A (d.Y (Front.move d A q x)) := by
    rw [e,(Front.hinge_xy d A t).1,(Front.hinge_xy d A t).2]
  obtain ⟨w,_,rfl⟩ := H.on_joint hx ⟨l,u.le⟩ f y
  apply False.elim
  apply off
  simp only [turn,attachment,SaddleKin.line]
  ring

variable {m : ℕ} {J : SingleCut.Instance m} {r D : ℝ}
  (Z : Scheme J) (S : Scale J r D)

theorem nominal_depth (b : Blade J) {k : ℕ} (lo : 2 ≤ k)
    (hi : k < (tileView Z S (Front.dial r (home J)) (.inr b)).size) :
    let q := Front.dial r (home J)
    let W := tileView Z S q (.inr b)
    0 < Front.depth r (Front.put Z S q b (W.atNum k)) := by
  intro q W
  have m := Front.small_dial S.left.toSmall (Front.home_clear J) b
  rcases b with l|t
  · let E := (Z.board S).bladeL l
    obtain ⟨d,o⟩ := other_turn W lo hi
    change turn E.edge.val (E.poly.next E.edge).val _ ≠ 0 at o
    rw [E.left,E.right] at o
    exact clear_depth (Front.soundL Z S l) (Front.panelL Z S l d) m _ _ o
  · let E := (Z.board S).bladeR t
    obtain ⟨d,o⟩ := other_turn W lo hi
    change turn E.edge.val (E.poly.next E.edge).val _ ≠ 0 at o
    rw [E.left,E.right] at o
    exact clear_depth (Front.soundR Z S t) (Front.panelR Z S t d) m _ _ o

open SaddleMount.ExplicitNormal (dot)
open SaddleMount.EffectivePlane (lift_dot inner)
open SaddleMount.Strip (value)
open SaddleMount.Strip.Source (wire radial radial_spec sourceRadius)
open SaddleMount.Strip.Source.Station (supportRaw supportRaw_eq)

def datum (J : SingleCut.Instance m) := supportRaw (radial (wire J))

theorem read_depth (J : SingleCut.Instance m) {p : SaddleKin.V} {y : Vec}
    (h : lift y = SaddleKin.coords p) :
    (value y (datum J) : ℝ) = -Front.depth (sourceRadius (wire J)) p := by
  rw [datum,value,Rat.cast_sub,←lift_dot,h,(supportRaw_eq _).1,(supportRaw_eq _).2,radial_spec]
  simp only [SaddleKin.coords,inner,SaddleMount.Strip.Source.Z,Front.depth,SaddleKin.Q]
  ring

variable (J)

section
attribute [local irreducible] View.size Front.put tileView Front.depth View.atNum
set_option maxHeartbeats 90000 in
theorem side_depth (b : Blade J) {k : ℕ} (lo : 2 ≤ k) (hi : k < sideCount J (.inr b)) :
    value (label J (.inr b) k) (datum J) < 0 := by
  unfold sideCount view initial at hi
  have e := read_depth J (p:=bladeVertex J b k) (label_spec J (.inr b) k)
  have c : 0 < Front.depth (sourceRadius (wire J)) (bladeVertex J b k) := by
    unfold bladeVertex view initial
    exact nominal_depth (build J) (explicit_scale J) b lo hi
  exact_mod_cast e.trans_lt (neg_neg_of_pos c)

end

theorem base_zero (p : DividerTree.Support (groups J)) (k : ℕ) :
    value (label J (.inl p) k) (datum J) = 0 := by
  let r := sourceRadius (wire J)
  let C := (explicit_scale J).leftChain
  let z := (view J (.inl p)).atNum k
  have e := read_depth J (p:=C.onto r z) (label_spec J (.inl p) k)
  have h : Front.depth r (C.onto r z) = 0 := C.onto_plane _ _
  rw [show Front.depth (sourceRadius (wire J)) _ = 0 from h,neg_zero] at e
  exact_mod_cast e

#print axioms side_depth
#print axioms base_zero
end PairedInteger.Strip
end
