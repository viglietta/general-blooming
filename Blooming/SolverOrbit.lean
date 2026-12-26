import SolverRepeat
import SolverChain
import SolverProduct

namespace Bridge.Workspace
open Complexity ConvexUnfolding GateInit SectionE.RegisteredPairMaps

variable {X Y : Type} {s f g : X → Word} {u : Y → Word}

theorem repeat_space_boot (a : Space s f) (init : Y → X) (out : Y → Word)
    (start : Space u (fun y => s (init y))) {size : ℕ → ℕ} (p : PolynomialBound size)
    (h : ∀ y, Orbit s f (size (u y).length) (init y) (out y)) : Space u out := by
  obtain ⟨i,w,c,k,pi,pw,r⟩ := start
  obtain ⟨j,v,d,l,pj,pv,t⟩ := a
  have m := PolynomialBound.power c k
  have n := (PolynomialBound.power d l).comp p
  refine certify (cat_poly (const_poly [false]) pi)
    (Chain.turn_poly pw pj (restart_poly pj pv))
    ((m.add n).add (PolynomialBound.constant 1)) (fun y => ?_)
  exact Chain.first (r y) (by omega) (Chain.second _ _ ((h y).run t) (by omega))

namespace Space

theorem cat (a : Space s f) (b : Space s g) : Space s (fun x => f x ++ g x) :=
  ((a.pair b).map (cat_poly firstWord_polyTime secondWord_polyTime)).change
    (fun _ => by rw [firstWord_pair,secondWord_pair])

theorem cond {test : X → Bool} (c : Space s (fun x => [test x])) (a : Space s f)
    (b : Space s g) : Space s (fun x => if test x then f x else g x) := by
  have select := cond_poly firstWord_polyTime (firstWord_polyTime.comp secondWord_polyTime)
    (secondWord_polyTime.comp secondWord_polyTime)
  apply ((c.pair (a.pair b)).map select).change
  intro x
  simp only [Function.comp_apply,firstWord_pair,secondWord_pair,List.headD_cons]

theorem orbit (start : Y → X) (step : X → X) (halt : X → Bool)
    (a : Space u (fun y => s (start y))) (b : Space s (fun x => s (step x)))
    (c : Space s (fun x => [halt x])) (N : Y → ℕ)
    {size : ℕ → ℕ} (p : PolynomialBound size)
    (live : ∀ y k, k ≤ N y → (s (step^[k] (start y))).length ≤ size (u y).length)
    (before : ∀ y k, k < N y → halt (step^[k] (start y)) = false)
    (last : ∀ y, halt (step^[N y] (start y)) = true) :
    Space u (fun y => s (step^[N y] (start y))) := by
  let call := fun x => [halt x] ++ (if halt x then s x else s (step x))
  have fast : Space s call := c.cat (c.cond (.id s) b)
  refine repeat_space_boot fast start _ a p (fun y => ?_)
  have suffix (r k : ℕ) (e : k+r = N y) :
      Orbit s call (size (u y).length) (step^[k] (start y)) (s (step^[N y] (start y))) := by
    induction r generalizing k with
    | zero =>
      rw [Nat.add_zero] at e
      subst k
      exact .done (live y _ le_rfl) (by simp [call,last])
    | succ r ih =>
      refine .next (live y k (by omega)) ?_ (ih (k+1) (by omega))
      simp [call,before y k (by omega),Function.iterate_succ_apply']
  exact suffix (N y) 0 (Nat.zero_add _)

end Space

#print axioms repeat_space_boot
#print axioms Space.cat
#print axioms Space.cond
#print axioms Space.orbit
end Bridge.Workspace
