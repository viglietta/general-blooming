import SolverTriangularSpec

namespace Bridge.Workspace.Triangular.BoxCut
open Complexity Bridge.GateInit LeanCanny.ETR FiniteDrawing.FiniteZero
open Boundary.Syntax (slot total_space)
open BoxSyntax (params_space square_space minus_space lift_space)
open SectionTerms (applyAt_space pair_space)
open Bridge.Emit (ones)

variable {X : Type} {s : X → Word} {k n d offset a : X → ℕ} {P t : X → Term}

theorem place_space (hn : Space s (fun x => ones (n x)))
    (hk : Space s (fun x => ones (k x))) (hd : Space s (fun x => ones (d x)))
    (ho : Space s (fun x => ones (offset x))) (ha : Space s (fun x => ones (a x)))
    (hp : Space s (fun x => (P x).toData.toBits)) :
    Space s (fun x => (place (n x) (k x) (d x) (offset x) (a x) (P x)).toData.toBits) := by
  apply hp.replaceTerm (v:=fun x => placeVar (n x) (k x) (d x) (offset x) (a x))
  intro Y u x i ctx hi
  have addr := (hd.unarySucc.lift x ctx).unaryAdd ((ho.lift x ctx).unaryAdd hi)
  have m := Short.ofUnary (hn.lift x ctx)
  have low := (Short.ofUnary hi).lt_bit m
  have sub := (Short.ofUnary hi).sub m
  have high := sub.lt_bit (Short.ofUnary (hk.lift x ctx))
  have aux := (ha.lift x ctx).unaryAdd (Space.onesOfShort sub hi (fun _ => Nat.sub_le _ _))
  have zero : Space u (fun _ => (Term.const 0).toData.toBits) := Space.poly (const_poly _)
  apply (low.cond addr.variableTerm (high.cond aux.variableTerm zero)).change
  intro y
  by_cases h : i y < n (x y)
  · simp [placeVar,h,slot]
  by_cases v : i y - n (x y) < k (x y) <;> simp [placeVar,h,v]

theorem plain_space (hn : Space s (fun x => ones (n x))) (hk : Space s (fun x => ones (k x)))
    (hp : Space s (fun x => (P x).toData.toBits)) (ht : Space s (fun x => (t x).toData.toBits)) :
    Space s (fun x => (BoxSyntax.lift (n x) 0 (k x) (plain (n x) (k x) (P x))
      (height (n x) (k x) (t x))).toData.toBits) := by
  have zero := Space.unaryConst s 0
  have dim := params_space hn hk
  exact lift_space hn zero hk (place_space hn hk dim zero hn.unarySucc.unarySucc hp)
    (applyAt_space hn dim zero ht)

theorem distance_space (hn : Space s (fun x => ones (n x))) (hk : Space s (fun x => ones (k x))) :
    Space s (fun x => (distance (n x) (k x)).toData.toBits) := by
  have off := (params_space (hn.unaryAdd hn) ((Space.unaryConst s 1).unaryAdd hk)).unarySucc
  apply total_space (f:=fun x => delta (n x) (k x)) hn
  intro Y v x i ctx hi
  have a := off.lift x ctx
  have b := hn.lift x ctx
  exact square_space (minus_space (a.unaryAdd hi).variableTerm
    (a.unaryAdd (b.unaryAdd hi)).variableTerm)

theorem double_space (hn : Space s (fun x => ones (n x))) (hk : Space s (fun x => ones (k x)))
    (hp : Space s (fun x => (P x).toData.toBits)) (ht : Space s (fun x => (t x).toData.toBits)) :
    Space s (fun x => (BoxSyntax.lift (n x+n x) 0 (1+k x) (double (n x) (k x) (P x) (t x))
      (distance (n x) (k x))).toData.toBits) := by
  have zero := Space.unaryConst s 0
  have extra := (Space.unaryConst s 1).unaryAdd hk
  have dim := params_space (hn.unaryAdd hn) extra
  have a := (hn.unaryAdd hn).unarySucc.unarySucc.unarySucc
  exact lift_space (hn.unaryAdd hn) zero extra (pair_space hn
    (place_space hn hk dim zero a hp) (applyAt_space hn dim zero ht)
    (place_space hn hk dim hn a hp) (applyAt_space hn dim hn ht))
    (distance_space hn hk)

#print axioms plain_space
#print axioms double_space
end Bridge.Workspace.Triangular.BoxCut
