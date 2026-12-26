import SolverRunClock
import SolverUnary

namespace Bridge.Workspace
open Complexity ConvexUnfolding GateInit SectionE.RegisteredPairMaps
open Emit (ones ones_length)
noncomputable section
namespace RunClock

def state (z : ℕ × Word) := pairWords (ones z.1) z.2
def advance (step : Word → Word) (z : ℕ × Word) := (z.1,tick step z.1 z.2)

theorem advance_spec (step : Word → Word) (n : ℕ) (w : Word) (j : ℕ) :
    (advance step)^[j] (n,w) = (n,(tick step n)^[j] w) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply',ih]
    exact Prod.ext rfl (Function.iterate_succ_apply' (tick step n) j w).symm

theorem clip {X : Type} {s f : X → Word} {n : X → ℕ}
    (a : Space s f) (b : Space s (fun x => ones (n x))) :
    Space s (fun x => (f x).take (n x)) := by
  apply ((a.pair b).map (take_poly firstWord_polyTime secondWord_polyTime)).change
  intro x
  rw [firstWord_pair,secondWord_pair,ones_length]

theorem advance_space {step : Word → Word} (h : PolyTime step) :
    Space state (fun z => state (advance step z)) := by
  have cm : Space state (fun z => ones z.1) := (Space.poly firstWord_polyTime).change (fun _ => firstWord_pair _ _)
  have cw : Space state (fun z => z.2) := (Space.poly secondWord_polyTime).change (fun _ => secondWord_pair _ _)
  apply cm.pair
  exact (cw.map (Emit.head_poly polyTime_id)).cond cw
    (clip (cw.map (h.comp (Emit.tail_poly polyTime_id))) cm)

theorem pad_run {init step : Word → Word} {n : Word → ℕ}
    (hi : PolyTime init) (hs : PolyTime step)
    (hn : Space _root_.id (fun w => ones (n w))) :
    Space _root_.id (fun w => ((tick step (n w))^[limit (n w)] (start (n w) (init w))).tail) := by
  let boot w := (n w,start (n w) (init w))
  have initSpace : Space _root_.id init := Space.poly hi
  have ready : Space _root_.id (fun w => state (boot w)) :=
    hn.pair (clip ((Space.poly (const_poly [false])).cat initSpace) hn)
  have count : Short id (fun w => limit (n w)) :=
    (Short.ofUnary hn.unarySucc).mul (Short.two_pow hn)
  obtain ⟨bits,hb,eb⟩ := count
  obtain ⟨c,k,bd⟩ := hn.length
  have size := (PolynomialBound.power c k)
  have bound := (((PolynomialBound.constant 2).mul size).add (PolynomialBound.constant 1)).add size
  have run := Space.iterate boot (advance step) bits ready (advance_space hs) hb bound
    (by
      intro w j _
      have le : n w ≤ powerBound c k w.length := by simpa only [ones_length,id_eq] using bd w
      simp only [boot,advance_spec,state,pairWords_length,ones_length,id_eq]
      have e := small step (n w) (init w) j
      omega)
  apply (run.map (Emit.tail_poly secondWord_polyTime)).change
  intro w
  simp only [boot,advance_spec,state,secondWord_pair,eb]

end RunClock

theorem Space.total {X : Type} {s f : X → Word} (a : Space s f) :
    ∃ g : Word → Word, Space _root_.id g ∧ ∀ x, g (s x) = f x := by
  obtain ⟨init,step,c,k,hi,hs,run⟩ := a
  have bits : Space _root_.id (fun w => ones (powerBound c k w.length)) :=
    Space.poly (Short.unary_power c k)
  refine ⟨_,RunClock.pad_run hi hs bits.unarySucc,fun x => ?_⟩
  rw [RunClock.correct (run x)]
  rfl

#print axioms Space.total
end
end Bridge.Workspace
