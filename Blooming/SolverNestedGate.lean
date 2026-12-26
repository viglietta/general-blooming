import SolverNestedTape

namespace Bridge.Workspace.Descent.Network
open Complexity SourceSpace ConvexUnfolding GateInit SectionE.RegisteredPairMaps
open Emit (ones)
noncomputable section
variable {X : Type} {G : Network X}

theorem gate_space (h : Effective G) (a b : Bool) :
    Space G.encode (fun q => [q.gate a b]) := by
  obtain ⟨ctx,l,r,d,_⟩ := unpack G
  have terminal := h.stop.lift Frame.x ctx
  have answer := h.bit.lift Frame.x ctx
  have last := (Short.ofUnary d).zero_bit
  have equal : Space G.encode (fun q => [decide (q.a = q.b)]) := by
    apply ((l.pair r).map (eq_poly firstWord_polyTime secondWord_polyTime)).change
    intro q
    rw [firstWord_pair,secondWord_pair]
    simp only [List.cons.injEq,and_true]
    rw [Bool.eq_iff_iff,decide_eq_true_eq,decide_eq_true_eq]
    exact Subtype.ext_iff.symm
  have endbit := equal.cond (Space.poly (const_poly [true])) (Space.poly (const_poly [a]))
  have mode := (waiting h).cond (Space.poly (const_poly [a || b])) (Space.poly (const_poly [a && b]))
  apply (terminal.cond answer (last.cond endbit mode)).change
  intro q
  by_cases leaf : G.rank q.x = 0
  · simp [Frame.gate,leaf]
  by_cases zero : q.depth = 0
  · by_cases eq : q.a = q.b <;> simp [Frame.gate,leaf,zero,eq]
  by_cases e : 0 < q.wait <;> simp [Frame.gate,leaf,zero,e]

theorem child_space (h : Effective G) (b : Bool) :
    Space G.encode (fun q => G.encode (q.child b)) := by
  obtain ⟨ctx,l,r,d,w⟩ := unpack G
  have terminal := h.stop.lift Frame.x ctx
  have last := (Short.ofUnary d).zero_bit
  have call := init_space (x:=fun q : G.Frame => G.call q.x q.a q.b) h
    (h.call Frame.x Frame.a Frame.b ctx l r)
  have more := tape_space ctx l r d (w.cat (Space.poly (const_poly [b])))
  have median : Space G.encode (fun q => (q.fill []).val) :=
    Succinct.resize_space (h.width.lift Frame.x ctx) (w.cat (Space.poly (const_poly [])))
  have reduced := Space.onesOfShort ((Short.ofUnary d).sub (Short.const G.encode 1)) d
    (fun _ => Nat.sub_le _ _)
  have left : Space G.encode (fun q => (if b then q.fill [] else q.a).val) := by
    cases b
    · exact l
    · exact median
  have right : Space G.encode (fun q => (if b then q.b else q.fill []).val) := by
    cases b
    · exact median
    · exact r
  have less := tape_space ctx left right reduced (Space.poly (const_poly []))
  apply (terminal.cond (Space.id _) (last.cond call ((waiting h).cond more less))).change
  intro q
  by_cases leaf : G.rank q.x = 0
  · simp [Frame.child,leaf]
  by_cases zero : q.depth = 0
  · simp [Frame.child,leaf,zero]
  by_cases extra : 0 < q.wait
  · simp only [Frame.child,leaf,zero,extra,decide_false,decide_true,Bool.false_eq_true,
      ite_false,ite_true,dite_eq_left]
    rfl
  · simp only [Frame.child,leaf,zero,extra,decide_false,Bool.false_eq_true,
      ite_false]
    rfl

#print axioms gate_space
#print axioms child_space
end
end Bridge.Workspace.Descent.Network
