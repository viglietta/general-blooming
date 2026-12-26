import SolverCompanionSpace
import SolverGuard

namespace Bridge.Workspace
open Complexity ConvexUnfolding GateInit
variable {X : Type} {s : X → Word} {p : X → Prop} [DecidablePred p]

theorem Space.whenTrue {f : Subtype p → Word}
    (check : Space s (fun x => [decide (p x)]))
    (a : Space (fun x : Subtype p => s x.val) f) :
    Space s (fun x => if h : p x then f ⟨x,h⟩ else [false]) := by
  obtain ⟨init,step,c,k,hi,hs,run⟩ := a
  apply Space.comp _ (check.cat (Space.id s))
  change Space (fun x => decide (p x) :: s x) _
  refine certify (Guard.start_poly (ok:=fun w => w.headD false)
    (Emit.head_poly polyTime_id) (hi.comp (Emit.tail_poly polyTime_id)))
    (Guard.turn_poly hs) ((PolynomialBound.power c k).add (PolynomialBound.constant 1))
    (fun x => ?_)
  by_cases yes : p x
  · simp only [Guard.start,List.headD_cons,decide_eq_true yes,ite_true,
      dite_eq_left yes,Function.comp_apply,List.tail_cons]
    exact Guard.resume ((run ⟨x,yes⟩).raise (powerBound_mono c k (Nat.le_succ _)))
  · simp only [Guard.start,List.headD_cons,decide_eq_false yes,Bool.false_eq_true,
      ite_false,dite_eq_right yes]
    exact Guard.reject _ _

theorem Short.whenTrue {f : Subtype p → ℕ}
    (check : Space s (fun x => [decide (p x)]))
    (a : Short (fun x : Subtype p => s x.val) f) :
    Short s (fun x => if h : p x then f ⟨x,h⟩ else 0) := by
  obtain ⟨w,hw,e⟩ := a
  refine ⟨_,Space.whenTrue (p:=p) check hw,fun x => ?_⟩
  dsimp only
  split
  · exact e _
  · rfl

theorem ExactInt.whenTrue {f : Subtype p → ℤ}
    (check : Space s (fun x => [decide (p x)]))
    (a : ExactInt (fun x : Subtype p => s x.val) f) :
    ExactInt s (fun x => if h : p x then f ⟨x,h⟩ else 0) := by
  obtain ⟨w,hw,bd⟩ := a.width
  refine ⟨?_,_,Short.whenTrue (p:=p) check hw,fun x => ?_⟩
  · intro Y t x m ctx hm pos
    let q (y : Y) := p (x y)
    let lift (y : Subtype q) : Subtype p := ⟨x y.val,y.property⟩
    have value := a.query lift (ctx.pull Subtype.val) (hm.pull Subtype.val) (fun y => pos y.val)
    apply (Short.whenTrue (p:=fun y => p (x y)) (check.lift x ctx) value).change
    intro y
    by_cases good : p (x y)
    · simp [good,lift]
    · simp [good,reduced]
  · split
    · exact bd _
    · simp

end Bridge.Workspace

namespace FiniteDrawing.FiniteZero.Thom
open Bridge.Workspace Complexity
variable {X : Type} {s : X → Word} {p : X → Prop} [DecidablePred p]

theorem PolyAccess.whenTrue {P : Subtype p → Poly}
    (check : Space s (fun x => [decide (p x)]))
    (a : PolyAccess (fun x : Subtype p => s x.val) P) :
    PolyAccess s (fun x => if h : p x then P ⟨x,h⟩ else 0) := by
  obtain ⟨f,hf,e⟩ := a
  refine ⟨fun x j => if h : p x then f ⟨x,h⟩ j else 0,?_,?_⟩
  · intro Y t x j ctx hj
    let lift (y : {y : Y // p (x y)}) : Subtype p := ⟨x y.val,y.property⟩
    exact ExactInt.whenTrue (p:=fun y => p (x y)) (check.lift x ctx)
      (hf lift (ctx.pull Subtype.val) (hj.pull Subtype.val))
  · intro x j
    dsimp only
    split
    · exact e _ _
    · simp

namespace Companion
theorem Family.ofFin {k : X → ℕ} {P : ∀ x, Fin (k x) → Poly} (hk : Short s k)
    (h : ∀ {Y : Type} {t : Y → Word} (x : Y → X) (i : ∀ y, Fin (k (x y))),
      Space t (fun y => s (x y)) → Short t (fun y => (i y).val) →
        PolyAccess t (fun y => P (x y) (i y))) : Family s P := by
  intro Y t x j ctx hj
  let valid (y : Y) := j y < k (x y)
  let idx (y : Subtype valid) : Fin (k (x y.val)) := ⟨j y.val,y.property⟩
  have read := h (fun y : Subtype valid => x y.val) idx (ctx.pull Subtype.val) (hj.pull Subtype.val)
  have check := hj.lt_bit (hk.lift x ctx)
  have result := PolyAccess.whenTrue (p:=fun y => j y < k (x y)) check read
  have full := PolyAccess.cond check result (PolyAccess.one t)
  convert full using 1
  funext y
  by_cases good : j y < k (x y) <;> simp [good,extend,idx]

end Companion
#print axioms Companion.Family.ofFin
end FiniteDrawing.FiniteZero.Thom
