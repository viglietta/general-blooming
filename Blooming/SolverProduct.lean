import SolverSpace

namespace Bridge.Workspace
open Complexity ConvexUnfolding GateInit
open Emit (tail_poly)
open SectionE.RegisteredPairMaps

namespace Product

def start (i j : Word → Word) (w : Word) := false :: pairWords (j w) (i w)

def left (saved r : Word) :=
  if r.headD false then false :: true :: pairWords r.tail saved
  else false :: false :: pairWords saved r.tail

def right (saved r : Word) :=
  if r.headD false then true :: pairWords saved r.tail
  else false :: true :: pairWords saved r.tail

def step (a b : Word → Word) (w : Word) :=
  let saved := firstWord w.tail
  let current := secondWord w.tail
  if w.headD false then right saved (b current) else left saved (a current)

theorem start_poly {i j : Word → Word} (hi : PolyTime i) (hj : PolyTime j) :
    PolyTime (start i j) :=
  cat_poly (const_poly [false]) (pair_poly hj hi)

theorem step_poly {a b : Word → Word} (ha : PolyTime a) (hb : PolyTime b) :
    PolyTime (step a b) := by
  have t := tail_poly polyTime_id
  have u := firstWord_polyTime.comp t
  have v := secondWord_polyTime.comp t
  have p := ha.comp v
  have q := hb.comp v
  have y := pair_poly u (tail_poly q)
  exact cond_poly polyTime_id
    (cond_poly q (cat_poly (const_poly [true]) y) (cat_poly (const_poly [false,true]) y))
    (cond_poly p (cat_poly (const_poly [false,true]) (pair_poly (tail_poly p) u))
      (cat_poly (const_poly [false,false]) (pair_poly u (tail_poly p))))

def budget (n m : ℕ) := 2*(n+m)+2

variable {a b : Word → Word} {n m : ℕ} {u v x y : Word}

theorem run_right (hu : u.length ≤ n) (h : Run b m y v) :
    Run (step a b) (budget n m) (true :: pairWords u y) (pairWords u v) := by
  induction h with
  | done f g h =>
    apply Run.done
    · rw [List.length_cons,pairWords_length,budget]; omega
    · rw [pairWords_length,budget]; omega
    · simp [step,right,h]
  | next f h _ ih =>
    refine Run.next ?_ ?_ ih
    · rw [List.length_cons,pairWords_length,budget]; omega
    · simp [step,right,h]

theorem run (h : Run a n x u) (g : Run b m y v) :
    Run (step a b) (budget n m) (false :: pairWords y x) (pairWords u v) := by
  have hy : y.length ≤ m := by cases g <;> assumption
  induction h with
  | done f e h =>
    refine Run.next ?_ ?_ (run_right e g)
    · rw [List.length_cons,pairWords_length,budget]; omega
    · simp [step,left,h]
  | next f h _ ih =>
    refine Run.next ?_ ?_ ih
    · rw [List.length_cons,pairWords_length,budget]; omega
    · simp [step,left,h]

end Product

theorem Space.pair {X : Type} {s f g : X → Word} (a : Space s f) (b : Space s g) :
    Space s (fun x => pairWords (f x) (g x)) := by
  obtain ⟨i,p,c,k,hi,hp,h⟩ := a
  obtain ⟨j,q,d,l,hj,hq,u⟩ := b
  have size : PolynomialBound (fun t => Product.budget (powerBound c k t) (powerBound d l t)) :=
    ((PolynomialBound.constant 2).mul
      ((PolynomialBound.power c k).add (PolynomialBound.power d l))).add (PolynomialBound.constant 2)
  exact certify (Product.start_poly hi hj) (Product.step_poly hp hq) size
    (fun x => Product.run (h x) (u x))

#print axioms Space.pair
end Bridge.Workspace
