import StripNominalDepth
import TerminalAttach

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

theorem next_number (W : View) {k : ℕ} (hk : k < W.size) :
    (W.P.labels W.i (W.select k)).val = W.atNum k ∧
    (W.P.next (W.P.labels W.i (W.select k))).val = W.atNum ((k+1)%W.size) := by
  have h := (directed W (W.P.labels W.i (W.select k))).2.2
  have e : W.P.ordinal W.i (W.P.labels W.i (W.select k)) = k := by
    change ((W.P.labels W.i).symm (W.P.labels W.i (W.select k))).val = _
    rw [Equiv.symm_apply_apply,View.select,dite_eq_left hk]
  exact ⟨rfl,by rw [e] at h; exact h.symm⟩

theorem neighbor_diff (W : View) {k : ℕ} (hk : k < W.size) :
    W.atNum k ≠ W.atNum ((k+1)%W.size) := by
  let i := W.P.labels W.i (W.select k)
  have f := next_number W hk
  exact fun e => (W.P.edge_next i).diff (Subtype.ext (f.1.trans (e.trans f.2.symm)))

variable {m : ℕ} (J : SingleCut.Instance m)

theorem blade_head (b : Blade J) : (sides J (.inr b)).2 = 0 := by
  cases b with
  | inl i => rw [sides,Paired.mountL_codes]
  | inr i => rw [sides,Paired.mountR_codes]

theorem chart_inj (C : DividerSpine.Chain) (r : ℝ) {x y : SaddlePolygon.Point}
    (h : SaddleKin.coords (C.onto r x) = SaddleKin.coords (C.onto r y)) : x = y :=
  C.onto_injective _ (SaddleKin.V.ext (congrArg Prod.fst h)
    (congrArg (fun p => p.2.1) h) (congrArg (fun p => p.2.2) h))

attribute [local irreducible] label view tileView View.atNum

set_option maxHeartbeats 120000 in
theorem hinge (b : Blade J) :
    value (label J (.inr b) 0) (datum J) = 0 ∧ value (label J (.inr b) 1) (datum J) = 0 ∧
    label J (.inr b) 0 ≠ label J (.inr b) 1 := by
  let t := (build J).D.mount b
  let i : Tile J := .inl t
  let k := (sides J (.inr b)).1
  obtain ⟨_,f,_,a⟩ := incidence J (.inr b) (by simp [Scheme.root])
  rw [blade_head] at a
  let W := view J i
  have u : k < W.size := f
  have ne : label J i k ≠ label J i ((k+1)%sideCount J i) := by
    intro g
    have z := (label_spec J i k).symm.trans ((congrArg lift g).trans (label_spec J i _))
    have h := chart_inj (explicit_scale J).leftChain (SaddleMount.Strip.Source.sourceRadius
      (SaddleMount.Strip.Source.wire J)) (x:=W.atNum k) (y:=W.atNum ((k+1)%sideCount J i)) z
    exact neighbor_diff W u h
  have w : 1 < sideCount J (.inr b) := lt_of_lt_of_le (by decide) (sizes J (.inr b)).1
  change same (edge J i k) (edge J (.inr b) 0) at a
  simp only [same,edge,zero_add,Nat.mod_eq_of_lt w,Prod.swap_prod_mk,Prod.mk.injEq] at a
  rcases a with ⟨p,q⟩|⟨p,q⟩
  · rw [←p,←q]
    exact ⟨base_zero J t _,base_zero J t _,ne⟩
  · rw [←p,←q]
    exact ⟨base_zero J t _,base_zero J t _,ne.symm⟩

theorem blade_strict (b : Blade J) {j k : ℕ} (hj : j ≤ 1)
    (lo : 2 ≤ k) (hi : k < sideCount J (.inr b)) :
    dot (label J (.inr b) k - label J (.inr b) j) (datum J).1 < 0 := by
  have h := hinge J b
  have t : value (label J (.inr b) j) (datum J) = 0 := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hj with rfl|rfl
    · exact h.1
    exact h.2.1
  have f := side_depth J b lo hi
  unfold value at t f
  rw [SaddleMount.ExplicitNormal.dot_sub,sub_lt_zero]
  exact (sub_lt_zero.mp f).trans_eq (sub_eq_zero.mp t).symm

#print axioms hinge
#print axioms blade_strict
end PairedInteger.Strip
end
