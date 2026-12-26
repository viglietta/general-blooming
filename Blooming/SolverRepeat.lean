import SolverSpace

namespace Bridge.Workspace
open Complexity ConvexUnfolding GateInit
open Emit (tail_poly)
open FiniteDrawing.Compile.Serial (Computes)

inductive Orbit {X : Type} (s f : X → Word) (n : ℕ) : X → Word → Prop where
  | done {x : X} {y : Word} (h : (s x).length ≤ n) (e : f x = true :: y) :
      Orbit s f n x y
  | next {x z : X} {y : Word} (h : (s x).length ≤ n) (e : f x = false :: s z)
      (tail : Orbit s f n z y) : Orbit s f n x y

def restart (boot step : Word → Word) (w : Word) :=
  let u := step w
  if u.headD false then
    if u.tail.headD false then true :: u.tail.tail else false :: boot u.tail.tail
  else u

variable {boot step : Word → Word} {n : ℕ}
theorem restart_poly (a : PolyTime boot) (b : PolyTime step) :
    PolyTime (restart boot step) := by
  have c := tail_poly b
  have d := tail_poly c
  exact cond_poly b (cond_poly c (cat_poly (const_poly [true]) d)
    (cat_poly (const_poly [false]) (a.comp d))) b

theorem Run.restart_run {x y z out : Word} {flag : Bool}
    (r : Run step n x y) (e : y = flag :: z)
    (h : if flag then z = out else Run (restart boot step) n (boot z) out) :
    Run (restart boot step) n x out := by
  induction r with
  | done small bound result =>
    rw [e] at result bound
    cases flag with
    | true =>
      change z = out at h
      subst out
      exact .done small (Nat.le_of_succ_le bound) (by simp [restart,result])
    | false =>
      change Run (restart boot step) n (boot z) out at h
      exact .next small (by simp [restart,result]) h
  | next small result _ ih =>
    exact .next small (by simp [restart,result]) (ih e)

variable {X Y : Type} {s f : X → Word}
theorem Orbit.run {x : X} {out : Word} {c k : ℕ} (o : Orbit s f n x out)
    (r : ∀ i, Run step (powerBound c k (s i).length) (boot (s i)) (f i)) :
    Run (restart boot step) (powerBound c k n) (boot (s x)) out := by
  induction o with
  | done h e =>
    exact ((r _).raise (powerBound_mono c k h)).restart_run e rfl
  | next h e _ ih =>
    exact ((r _).raise (powerBound_mono c k h)).restart_run e ih

theorem repeat_space_from (a : Space s f) (init : Y → X) (src g : Y → Word)
    (u : Computes src (fun y => s (init y))) {size : ℕ → ℕ} (b : PolynomialBound size)
    (h : ∀ y, Orbit s f (size (src y).length) (init y) (g y)) : Space src g := by
  obtain ⟨boot,step,c,k,p,q,r⟩ := a
  obtain ⟨start,v,e⟩ := u
  refine certify (p.comp v) (restart_poly p q) ((PolynomialBound.power c k).comp b) ?_
  intro y
  rw [Function.comp_apply,e]
  exact (h y).run r

theorem repeat_space (a : Space s f) (init : Y → X) (g : Y → Word)
    {size : ℕ → ℕ} (b : PolynomialBound size)
    (h : ∀ y, Orbit s f (size (s (init y)).length) (init y) (g y)) :
    Space (fun y => s (init y)) g :=
  repeat_space_from a init _ g (Computes.source _) b h

#print axioms Orbit.run
#print axioms repeat_space_from
#print axioms repeat_space
end Bridge.Workspace
