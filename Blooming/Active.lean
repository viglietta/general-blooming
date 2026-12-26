import Sweep
import MountPanels

namespace FreeNet
noncomputable section
open SaddleKin
variable {E V : Type} [Fintype E] [Fintype V]

def onLeaf (G : Network E V) (j₀ : V) (i : Pin E V) : Set (ℝ × ℝ) :=
  match i with
  | .inl l => SaddleMount.plateL (rig E V) G j₀ l
  | .inr k => SaddleMount.plateR (rig E V) G j₀ k

def rootOK (i : Pin E V) (p : SaddleKin.V) :=
  let r := rho E V
  let s := sc E V
  0 < Q (1/r^3) (r^10) p ∨
    ((side i).mount s).F (ix i) ((side i).Y p) < (side i).X p ∨
    ∃ t, |t-center (1/r) (1/r^40) (ix i)| ≤ 1/2 ∧ p = (side i).centerPt s (ix i) t

def safeDisk (G : Network E V) (j₀ : V) : Set (Angles E V) := {b |
  (rig E V).circle b ∧
  (∀ i y z, (y,z) ∈ onLeaf G j₀ i → rootOK i (moved b i y z)) ∧
  (∀ i j y z u w, i ≠ j → (y,z) ∈ onLeaf G j₀ i → (u,w) ∈ onLeaf G j₀ j →
    moved b i y z ≠ moved b j u w)}

theorem as_panel {G : Network E V} {j₀ : V} {i : Pin E V} {y z : ℝ}
    (h : (y,z) ∈ onLeaf G j₀ i) : (side i).Panel (sc E V) (ix i) (original i y z) := by
  rcases i with l|k
  · exact SaddleMount.panelL (rig E V) G j₀ l (i := num l) rfl rfl h
  · exact SaddleMount.panelR (rig E V) G j₀ k (j := num k) rfl rfl h

theorem plane_root {n T M E K L D : ℝ} (d : Side) (s : Scale n T M E K L D)
    {i : ℕ} (hi : 1 ≤ i) (hn : (i:ℝ) ≤ n) {p : SaddleKin.V} (hp : d.Panel s i p) :
    let z := d.rotate s i (d.flat s i) p
    (d.mount s).F i (d.Y z) < d.X z ∨
      ∃ t, |t-center n T i| ≤ 1/2 ∧ z = d.centerPt s i t := by
  have e := (d.panel_move s hi hn hp (d.flat s i)).2.1
  obtain ⟨c,w,x,hc,_,hw,hx,rfl⟩ := hp
  rcases hc.eq_or_lt with eq|pos
  · subst c
    right
    refine ⟨w,hw,?_⟩
    have z : add (sm (1-0) (d.centerPt s i w)) (sm 0 x) = d.centerPt s i w := by
      ext <;> simp [add,sm]
    rw [z,d.pinned s]
  · left
    apply sub_pos.mp
    rw [e,interpolate_Q x _ c (d.hinge_q s i w)]
    have hq : 0 < Q M K x := by linarith [(abs_le.mp hx.2.2).1,s.big,s.deep,s.small]
    exact mul_pos (mul_pos pos hq) (by linarith [d.flat_bound s hi hn])

structure OrderOK (x : Pin E V → ℝ) : Prop where
  range' : ∀ i, -(rho E V)^10 ≤ 2*x i ∧ x i ≤ flat i
  order : ∀ i j, side i = side j → ix j < ix i →
      2*|x j| ≤ (rho E V)^10 ∨ x i = flat i

theorem OrderOK.root {x : Pin E V → ℝ} (h : OrderOK x)
    {G : Network E V} {j₀ : V} {i : Pin E V} {y z : ℝ} (hp : (y,z) ∈ onLeaf G j₀ i) :
    rootOK i (moved (asSpin x) i y z) := by
  rw [placement]
  obtain ⟨hi,hn⟩ := range i
  rcases (h.range' i).2.eq_or_lt with eq|lt
  · rw [eq]
    exact Or.inr (plane_root _ _ hi hn (as_panel hp))
  have small : 2*|(-(rho E V)^10/2)| ≤ (rho E V)^10 := by
    have := (tiny E V).pos
    rw [abs_div,abs_neg,abs_of_pos (pow_pos this 10),abs_of_pos (by norm_num : (0:ℝ)<2)]
    linarith
  have lo := ((side i).interval (sc E V) hi hn small).1.trans_le
    (show -(rho E V)^10/2 ≤ x i by linarith [(h.range' i).1])
  exact ((side i).root_clear (sc E V) hi hn (as_panel hp) lo lt).imp_right Or.inr

theorem OrderOK.sep {x : Pin E V → ℝ} (h : OrderOK x)
    {G : Network E V} {j₀ : V} {i j : Pin E V} {y z u w : ℝ}
    (hi : (y,z) ∈ onLeaf G j₀ i) (hj : (u,w) ∈ onLeaf G j₀ j)
    (he : side i = side j) (hlt : ix j < ix i) :
    moved (asSpin x) i y z ≠ moved (asSpin x) j u w := by
  have hp := as_panel hi
  have hq := as_panel hj
  rw [← he] at hq
  rw [placement,placement,← he]
  intro bad
  have e := (side i).separated (sc E V) (range j).1 hlt (range i).2 hp hq
    (h.range' i).1 (h.order i j he hlt) (congrArg (side i).Y bad)
  rw [bad,sub_self] at e
  have := (tiny E V).pos
  exact (not_lt_of_ge (by positivity)) e

theorem same_ix {i j : Pin E V} (he : side i = side j) (h : ix j = ix i) : i = j := by
  have inj : ∀ {X : Type} [Fintype X] {a b : X}, num b = num a → a = b := by
    intro X inst a b h'
    exact (Fintype.equivFin X).injective (Fin.ext (Nat.succ.inj h'.symm))
  cases i <;> cases j <;> simp only [side, ix, Sum.inl.injEq, Sum.inr.injEq] at he h ⊢ <;> first | contradiction | exact inj h

theorem OrderOK.safe {x : Pin E V → ℝ} (h : OrderOK x)
    {G : Network E V} {j₀ : V} (opp : asSpin x ∈ (rig E V).disjointPlates G j₀) :
    asSpin x ∈ safeDisk G j₀ := by
  refine ⟨opp.1,fun _ _ _ hp => h.root hp,?_⟩
  intro i j y z u w ne hi hj
  by_cases he : side i = side j
  · rcases lt_or_gt_of_ne (fun eq => ne (same_ix he eq) : ix j ≠ ix i) with lt | gt
    · exact h.sep hi hj he lt
    · exact (h.sep hj hi he.symm gt).symm
  · rcases i with l|k <;> rcases j with m|n
    · exact (he rfl).elim
    · exact opp.2 l n y z u w hi hj
    · exact (opp.2 m k u w y z hj hi).symm
    · exact (he rfl).elim

end
end FreeNet
