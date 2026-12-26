import SolverSpace

namespace Bridge.Workspace
open Complexity ConvexUnfolding GateInit
open Emit (tail_poly head_poly)
open SectionE.RegisteredPairMaps

namespace Chain
variable {f g boot : Word → Word} {m n : ℕ} {x y z : Word}

def advance (boot : Word → Word) (v : Word) :=
  if v.headD false then false :: true :: boot v.tail else false :: false :: v.tail
def resume (v : Word) := if v.headD false then v else false :: true :: v.tail
def turn (f boot g : Word → Word) (w : Word) :=
  if w.headD false then resume (g w.tail) else advance boot (f w.tail)

theorem turn_poly (a : PolyTime f) (b : PolyTime boot) (c : PolyTime g) :
    PolyTime (turn f boot g) := by
  have l := a.comp (tail_poly polyTime_id)
  have r := c.comp (tail_poly polyTime_id)
  exact cond_poly polyTime_id
    (cond_poly r r (cat_poly (const_poly [false,true]) (tail_poly r)))
    (cond_poly l (cat_poly (const_poly [false,true]) (b.comp (tail_poly l)))
      (cat_poly (const_poly [false,false]) (tail_poly l)))

theorem second (f boot : Word → Word) (h : Run g m y z) (le : m + 1 ≤ n) :
    Run (turn f boot g) n (true::y) z := by
  induction h with
  | done small out e =>
    refine .done (by simp only [List.length_cons]; omega) (by omega) ?_
    simp [turn,resume,e,List.headD]
  | next small e _ ih =>
    refine .next (by simp only [List.length_cons]; omega) ?_ ih
    simp [turn,resume,e,List.headD]

theorem first (h : Run f m x y) (le : m + 1 ≤ n)
    (r : Run (turn f boot g) n (true::boot y) z) :
    Run (turn f boot g) n (false::x) z := by
  induction h with
  | done small _ e =>
    refine .next (by simp only [List.length_cons]; omega) ?_ r
    simp [turn,advance,e,List.headD]
  | next small e _ ih =>
    refine .next (by simp only [List.length_cons]; omega) ?_ (ih r)
    simp [turn,advance,e,List.headD]
end Chain

namespace Space
variable {X Y : Type} {s f g : X → Word} {t u : Y → Word}

theorem comp (b : Space f g) (a : Space s f) : Space s g := by
  obtain ⟨i,w,c,k,p,q,e⟩ := a
  obtain ⟨j,z,d,l,r,h,v⟩ := b
  have m := PolynomialBound.power c k
  have n := (PolynomialBound.power d l).comp m
  refine certify (cat_poly (const_poly [false]) p) (Chain.turn_poly q r h)
    ((m.add n).add (PolynomialBound.constant 1)) (fun x => ?_)
  refine Chain.first (e x) (by omega) (Chain.second _ _ (v x) ?_)
  have := powerBound_mono d l (e x).output
  omega

theorem map (a : Space s f) {v : Word → Word} (p : PolyTime v) :
    Space s (fun x => v (f x)) := (poly p).comp a

theorem lift (a : Space t u) (w : X → Y) (b : Space s (fun x => t (w x))) :
    Space s (fun x => u (w x)) := (a.pull w).comp b
end Space

#print axioms Space.comp
end Bridge.Workspace
