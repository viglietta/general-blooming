import SolverGraph
import SolverOrbit
import SolverDecide

namespace Bridge.Succinct
open Complexity SingleCut GateInit Emit ConvexUnfolding SectionE.RegisteredPairMaps
open SourceSpace

variable {m : ℕ} (edge : Edge) (w : Word)
def answer (a b : Bits m) := Space.path (near edge w) (decode m) m a b

theorem answer_ok (a b : Bits m) :
    answer edge w a b = true ↔ Reach (fun i j : Bits m => edge w i.val j.val = true) a b :=
  Space.path_iff _ _ _ (covers _) _ _

theorem terminal {v b : Bool} (h : Reach (Space.Step (near edge w) (decode m) m)
    (.done v,[]) (.done b,[])) : v = b := by
  suffices ∀ s t, Reach (Space.Step (near edge w) (decode m) m) s t →
      s = (.done v,[]) → t = (.done v,[]) from by
    have e := this _ _ h rfl
    cases e
    rfl
  intro s t p
  induction p with
  | refl => exact id
  | @step x y z e _ ih =>
    intro hx
    subst x
    exact ih (Eq.symm e)

def need (n m : ℕ) := 2*n+1+(m+1)*(8*m+8)
theorem small {s : Space.State (Bits m)} (h : Space.Good m s) :
    (state w s).length ≤ need w.length m := by
  have u := size_bound h
  rw [state,pairWords_length,need]
  omega

theorem path_run (a b : Bits m) :
    Workspace.Orbit id (drive edge) (need w.length m)
      (state w (.run m a b,[])) [answer edge w a b] := by
  let e := Space.Step (near edge w) (decode m) m
  suffices ∀ s t, Reach e s t → Space.Good m s → t = (.done (answer edge w a b),[]) →
      Workspace.Orbit id (drive edge) (need w.length m) (state w s) [answer edge w a b] from
    this _ _ (Space.runs (near edge w) (decode m) m m a b []) .empty rfl
  intro s t h
  induction h with
  | refl s =>
    intro good eq
    subst s
    exact .done (small w good) (finish_step edge _ _)
  | @step s u t hs rest ih =>
    intro good eq
    subst t
    by_cases last : ∃ v, s = (.done v,[])
    · obtain ⟨v,rfl⟩ := last
      have same : v = answer edge w a b := terminal edge w (m := m) (.step hs rest)
      subst v
      exact .done (small w good) (finish_step edge _ _)
    · have out := stack_step edge w s good (fun v h => last ⟨v,h⟩)
      have next : move edge w s = u := hs
      rw [next] at out
      have gu : Space.Good m u := Space.good_of_reach (.single hs) good
      exact .next (small w good) out (ih gu rfl)

def beginSearch (w : Word) :=
  let x := firstWord (secondWord w)
  let y := secondWord (secondWord w)
  pairWords (firstWord w) (SourceSpace.run (ones x.length) x y [])

theorem begin_poly : PolyTime beginSearch := by
  have a := fp secondWord_polyTime
  exact pair_poly firstWord_polyTime
    (run_poly (repeat_poly true a) a (sp secondWord_polyTime) (const_poly []))
theorem begin_ok (a b : Bits m) :
    beginSearch (pairWords w (pairWords a.val b.val)) = state w (.run m a b,[]) := by
  rw [beginSearch,firstWord_pair,secondWord_pair]
  simp only [firstWord_pair,secondWord_pair,a.property]
  rfl

theorem need_poly {p q : ℕ → ℕ} (a : PolynomialBound p) (b : PolynomialBound q) :
    PolynomialBound (fun i => need (p i) (q i)) := by
  have one := PolynomialBound.constant 1
  have eight := PolynomialBound.constant 8
  exact (((PolynomialBound.constant 2).mul a).add one).add
    ((b.add one).mul ((eight.mul b).add eight))

theorem need_mono {i j k l : ℕ} (a : i ≤ j) (b : k ≤ l) : need i k ≤ need j l :=
  Nat.add_le_add (by omega) (Nat.mul_le_mul (by omega) (by omega))

theorem raise_budget {w y : Word} {i j : ℕ}
    (h : Workspace.Orbit id (drive edge) i w y) (le : i ≤ j) :
    Workspace.Orbit id (drive edge) j w y := by
  induction h with
  | done a e => exact .done (a.trans le) e
  | next a e _ ih => exact .next (a.trans le) e ih

theorem search_space {X : Type} {s z : X → Word} {r : X → ℕ}
    (h : Admissible edge) (a b : ∀ x, Bits (r x))
    (u : Workspace.Space s z)
    (v : Workspace.Space s (fun x => (a x).val))
    (t : Workspace.Space s (fun x => (b x).val)) :
    Workspace.Space s (fun x => [answer edge (z x) (a x) (b x)]) := by
  obtain ⟨c,k,g⟩ := u.length
  obtain ⟨d,l,j⟩ := v.length
  have start := ((u.pair (v.pair t)).map begin_poly).change fun x => begin_ok (z x) (a x) (b x)
  refine Workspace.repeat_space_boot (drive_space h)
    (fun x => state (z x) (.run (r x) (a x) (b x),[])) _ start
    (need_poly (PolynomialBound.power c k) (PolynomialBound.power d l)) ?_
  intro x
  apply raise_budget edge (path_run edge (z x) (a x) (b x))
  exact need_mono (g x) ((a x).property ▸ j x)

#print axioms search_space
#print axioms answer_ok
end Bridge.Succinct
