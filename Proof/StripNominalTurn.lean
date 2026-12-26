import StripFacing

noncomputable section
namespace PairedInteger.Strip
open FreeNet.Distributed FreeNet.Distributed.Twelve
open FreeNet.Distributed.Twelve.ShellScale.Code FreeNet.Distributed.Twelve.ShellScale.Schedule
open SaddleMount.Strip.Source (explicit_scale)
open SaddleMount.EffectivePlane (lift R)
open scoped Classical
set_option maxHeartbeats 300000
set_option synthInstance.maxSize 512

open SaddleMount.ExplicitNormal (dot)
open SaddleMount.EffectivePlane (Plane)
open SaddleMount.Strip (value)

open SaddleMount.EffectivePlane (cross inner lift_dot)
open SaddlePolygon.Boundary (turn)
open SaddleMount.Strip.Source (Z wire sourceRadius radial radial_spec)
open SaddleMount.Strip.Source.Station (supportRaw_eq)

def nextId (s k : ℕ) := if k+1<s then k+1 else 0
def prevId (s k : ℕ) := if 0<k then k-1 else s-1

theorem next_mod {s k : ℕ} (h : k < s) : nextId s k = (k+1)%s := by
  unfold nextId
  split
  · exact (Nat.mod_eq_of_lt (by omega)).symm
  · rw [show k+1=s by omega,Nat.mod_self]

theorem around {s k : ℕ} (size : 3 ≤ s) (h : k < s) :
    let l := nextId s k
    let j := prevId s k
    let u := nextId s l
    l < s ∧ j < s ∧ u < s ∧ k ≠ l ∧ k ≠ j ∧ l ≠ j ∧ k ≠ u ∧ l ≠ u := by
  simp only [nextId,prevId]
  split_ifs <;> omega

theorem num_diff (W : View) {i j : ℕ} (hi : i < W.size) (hj : j < W.size) (ne : i ≠ j) :
    W.atNum i ≠ W.atNum j := by
  intro e
  rw [View.atNum,View.atNum,View.select,View.select,dite_eq_left hi,dite_eq_left hj] at e
  exact ne (congrArg Fin.val ((W.P.labels W.i).injective (Subtype.ext e)))

theorem num_turn (W : View) {i j k : ℕ} (hi : i < W.size) (hj : j < W.size)
    (hk : k < W.size) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) :
    turn (W.atNum i) (W.atNum j) (W.atNum k) ≠ 0 :=
  W.P.general (W.P.labels W.i (W.select i)).property
    (W.P.labels W.i (W.select j)).property (W.P.labels W.i (W.select k)).property
    (num_diff W hi hj ij) (num_diff W hi hk ik) (num_diff W hj hk jk)

theorem read_turn (C : DividerSpine.Chain) (r : ℝ)
    {a b c : SaddlePolygon.Point} {x y z u : Vec}
    (hx : lift x = SaddleKin.coords (C.onto r a)) (hy : lift y = SaddleKin.coords (C.onto r b))
    (hz : lift z = SaddleKin.coords (C.onto r c)) (hu : lift u = Z r)
    (ne : turn a b c ≠ 0) :
    dot (cross (y-x) (z-x)) u ≠ 0 := by
  have w : (dot (cross (y-x) (z-x)) u:ℝ) =
      -(C.T^2)*(1+2*(r^10)^2)*turn a b c := by
    simp only [lift,SaddleKin.coords,Z,Prod.mk.injEq,DividerSpine.Chain.onto] at hx hy hz hu
    simp only [dot,cross,Prod.fst_sub,Prod.snd_sub,Rat.cast_add,Rat.cast_sub,Rat.cast_mul,
      hx.1,hx.2.1,hx.2.2,hy.1,hy.2.1,hy.2.2,hz.1,hz.2.1,hz.2.2,hu.1,hu.2.1,hu.2.2,turn]
    ring
  have t := C.T_pos
  have e := w.trans_ne (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (by positivity))
    (by positivity)) ne)
  exact_mod_cast e

variable {m : ℕ} (J : SingleCut.Instance m)

attribute [local irreducible] label view View.atNum

theorem base_turn (p : DividerTree.Support (groups J)) {i j k : ℕ}
    (hi : i < sideCount J (.inl p)) (hj : j < sideCount J (.inl p))
    (hk : k < sideCount J (.inl p)) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) :
    let t := label J (.inl p)
    dot (cross (t j-t i) (t k-t i)) (datum J).1 ≠ 0 := by
  have z : lift (datum J).1 = Z (sourceRadius (wire J)) :=
    (supportRaw_eq _).1.trans (congrArg Z (radial_spec _))
  let W := view J (.inl p)
  exact read_turn (explicit_scale J).leftChain _ (a:=W.atNum i) (b:=W.atNum j) (c:=W.atNum k)
    (label_spec J _ i) (label_spec J _ j) (label_spec J _ k) z
    (num_turn W hi hj hk ij ik jk)

#print axioms base_turn
end PairedInteger.Strip
end
