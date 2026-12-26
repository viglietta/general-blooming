import SolverOrbit

namespace Bridge.Workspace.Stack
open Complexity ConvexUnfolding GateInit SectionE.RegisteredPairMaps
open Emit (ones head_poly tail_poly)

variable {X : Type} (s base : X → Word) (left right : X → X)
    (combine : X → Word → Word → Word)

def eval : ℕ → X → Word
  | 0, x => base x
  | n+1, x => combine x (eval n (left x)) (eval n (right x))

structure State (X : Type) where
  x : X
  depth : Word
  back : Bool
  both : Bool
  saved : Word
  result : Word
  stack : Word

def frame (b c : Bool) (w d a k : Word) : Word :=
  b :: c :: pairWords w (pairWords d (pairWords a k))

def code (z : State X) : Word :=
  pairWords z.result (frame z.back z.both (s z.x) z.depth z.saved z.stack)

def enter (x : X) (d k : Word) : State X := ⟨x,d,false,false,[],[],k⟩

def resume (r k : Word) : Word :=
  if decide (k = []) then true :: r else false :: pairWords r k

def step (z : State X) : Word :=
  if z.back then
    if z.both then resume (combine z.x z.saved z.result) z.stack
    else false :: code s (enter (right z.x) z.depth
      (frame true true (s z.x) [] z.result z.stack))
  else if decide (z.depth = []) then resume (base z.x) z.stack
  else false :: code s (enter (left z.x) z.depth.tail
    (frame true false (s z.x) z.depth.tail [] z.stack))

section Tools
variable {Y : Type} {u v w d a k : Y → Word}

private theorem fst (h : Space u (fun y => pairWords (v y) (w y))) : Space u v :=
  (h.map firstWord_polyTime).change fun _ => firstWord_pair _ _

private theorem snd (h : Space u (fun y => pairWords (v y) (w y))) : Space u w :=
  (h.map secondWord_polyTime).change fun _ => secondWord_pair _ _

private theorem push (b : Bool) (h : Space u w) : Space u (fun y => b :: w y) :=
  (Space.poly (const_poly [b])).cat h

private theorem frame_space (b c : Bool) (hw : Space u w) (hd : Space u d)
    (ha : Space u a) (hk : Space u k) :
    Space u (fun y => frame b c (w y) (d y) (a y) (k y)) :=
  push b (push c (hw.pair (hd.pair (ha.pair hk))))

theorem enter_space {x : Y → X} (hx : Space u (fun y => s (x y))) (hd : Space u d)
    (hk : Space u k) : Space u (fun y => code s (enter (x y) (d y) (k y))) :=
  (Space.poly (const_poly [])).pair
    (frame_space false false hx hd (Space.poly (const_poly [])) hk)

private theorem empty (h : Space u w) : Space u (fun y => [decide (w y = [])]) :=
  h.map (eq_poly polyTime_id (const_poly []))

private theorem resume_space (hw : Space u w) (hk : Space u k) :
    Space u (fun y => resume (w y) (k y)) :=
  (empty hk).cond (push true hw) (push false (hw.pair hk))
end Tools

theorem step_space (hbase : Space s base) (hl : Space s (s ∘ left)) (hr : Space s (s ∘ right))
    (hc : Space (fun z : X × Word × Word => pairWords (s z.1) (pairWords z.2.1 z.2.2))
      (fun z => combine z.1 z.2.1 z.2.2)) :
    Space (code s) (step s base left right combine) := by
  have full : Space (code s) (fun z => pairWords z.result
      (frame z.back z.both (s z.x) z.depth z.saved z.stack)) := Space.id _
  have result := fst full
  have rest := snd full
  have back : Space (code s) (fun z => [z.back]) := rest.map (head_poly polyTime_id)
  have both : Space (code s) (fun z => [z.both]) := rest.map (head_poly (tail_poly polyTime_id))
  have data : Space (code s) (fun z => pairWords (s z.x)
      (pairWords z.depth (pairWords z.saved z.stack))) :=
    rest.map (tail_poly (tail_poly polyTime_id))
  have x := fst data
  have d := fst (snd data)
  have tail := d.map (tail_poly polyTime_id)
  have a := fst (snd (snd data))
  have k := snd (snd (snd data))
  have nil : Space (code s) (fun _ => []) := Space.poly (const_poly [])
  have join := hc.lift (fun z : State X => (z.x,z.saved,z.result)) (x.pair (a.pair result))
  have first := enter_space s (x := fun z : State X => left z.x) (hl.lift State.x x) tail
    (frame_space true false x tail nil k)
  have second := enter_space s (x := fun z : State X => right z.x) (hr.lift State.x x) d
    (frame_space true true x nil result k)
  exact back.cond (both.cond (resume_space join k) (push false second))
    ((empty d).cond (resume_space (hbase.lift State.x x) k) (push false first))

#print axioms step_space
end Bridge.Workspace.Stack
