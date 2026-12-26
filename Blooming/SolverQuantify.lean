import SolverIteration

namespace Bridge.Workspace
open Complexity ConvexUnfolding GateInit SectionE.RegisteredPairMaps
open Emit (ones ones_length)

namespace Search
variable {X : Type} {s : X → Word} (n : X → ℕ) (P : X → Word → Bool)

theorem maximum (m : ℕ) : Controller.value (ones m) + 1 = 2^m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [ones,List.replicate_succ,Controller.value,Nat.pow_succ,← ih]
    unfold ones
    simp only [Bool.toNat_true]
    omega

theorem enumerates (w : Word) (m : ℕ) (e : w.length = m) :
    ∃ k ≤ Controller.value (ones m), decrement^[k] (ones m) = w := by
  have a := counter_bound w
  rw [e,← maximum] at a
  refine ⟨Controller.value (ones m) - Controller.value w,Nat.sub_le ..,?_⟩
  refine (counter_roundtrip _).trans (Eq.trans ?_ (counter_roundtrip w).symm)
  rw [Countdown.width,Countdown.value,ones_length,e,Nat.sub_sub_self (by omega)]

abbrev State (X : Type) := X × Word × Bool
def pack (s : X → Word) (z : State X) := pairWords (s z.1) (pairWords z.2.1 [z.2.2])
def initial (x : X) : State X := (x,ones (n x),P x (ones (n x)))
def advance (z : State X) : State X :=
  (z.1,decrement z.2.1,z.2.2 || P z.1 (decrement z.2.1))
def after (x : X) (k : ℕ) := (advance P)^[k] (initial n P x)

theorem fields (x : X) (k : ℕ) :
    (after n P x k).1 = x ∧ (after n P x k).2.1 = decrement^[k] (ones (n x)) := by
  induction k with
  | zero => exact ⟨rfl,rfl⟩
  | succ k ih =>
    rw [show after n P x (k+1) = advance P (after n P x k) from Function.iterate_succ_apply' ..]
    simp [advance,ih.1,ih.2,Function.iterate_succ_apply']

theorem seen (x : X) (k : ℕ) :
    (after n P x k).2.2 = true ↔ ∃ i ≤ k, P x (decrement^[i] (ones (n x))) = true := by
  induction k with
  | zero => simp [after,initial]
  | succ k ih =>
    rw [show after n P x (k+1) = advance P (after n P x k) from Function.iterate_succ_apply' ..]
    simp only [advance,Bool.or_eq_true,ih,(fields n P x k).1,(fields n P x k).2]
    constructor
    · rintro (⟨i,h,e⟩|e)
      · exact ⟨i,by omega,e⟩
      · exact ⟨k+1,le_rfl,by rwa [Function.iterate_succ_apply']⟩
    · rintro ⟨i,h,e⟩
      by_cases hi : i ≤ k
      · exact .inl ⟨i,hi,e⟩
      · rw [show i = k+1 by omega,Function.iterate_succ_apply'] at e
        exact .inr e

def result (x : X) := (after n P x (Controller.value (ones (n x)))).2.2
theorem result_ok (x : X) :
    result n P x = true ↔ ∃ w : Word, w.length = n x ∧ P x w = true := by
  rw [result,seen]
  constructor
  · rintro ⟨i,_,h⟩
    exact ⟨_,by rw [Countdown.width,ones_length],h⟩
  · rintro ⟨w,e,h⟩
    obtain ⟨i,a,rfl⟩ := enumerates w (n x) e
    exact ⟨i,a,h⟩

variable (test : Space (fun q : X × Word => pairWords (s q.1) q.2)
  (fun q => [P q.1 q.2]))
include test

theorem initial_space (sz : Space s (fun x => ones (n x))) :
    Space s (fun x => pack s (initial n P x)) :=
  (Space.id s).pair (sz.pair (test.lift (fun x => (x,ones (n x))) ((Space.id s).pair sz)))

theorem advance_space : Space (pack s) (fun z => pack s (advance P z)) := by
  have a : Space (pack s) (fun z => s z.1) :=
    (Space.poly firstWord_polyTime).change fun _ => firstWord_pair _ _
  have b : Space (pack s) (fun z => pairWords z.2.1 [z.2.2]) :=
    (Space.poly secondWord_polyTime).change fun _ => secondWord_pair _ _
  have w : Space (pack s) (fun z => z.2.1) :=
    (b.map firstWord_polyTime).change fun _ => firstWord_pair _ _
  have f : Space (pack s) (fun z => [z.2.2]) :=
    (b.map secondWord_polyTime).change fun _ => secondWord_pair _ _
  have d := w.map decrement_poly
  have e := test.lift (fun z : State X => (z.1,decrement z.2.1)) (a.pair d)
  refine a.pair (d.pair ?_)
  apply (f.cond (Space.poly (const_poly [true])) e).change
  intro z
  simp only [advance]
  cases z.2.2 <;> rfl

theorem result_space (sz : Space s (fun x => ones (n x))) :
    Space s (fun x => [result n P x]) := by
  obtain ⟨c,k,h⟩ := sz.length
  have two := PolynomialBound.constant 2
  have lim := ((two.mul PolynomialBound.identity).add (PolynomialBound.constant 1)).add
    ((two.mul (PolynomialBound.power c k)).add two)
  have z := Space.iterate (s:=pack s) (initial n P) (advance P) _
    (initial_space n P test sz) (advance_space P test) sz lim (fun x i _ => by
      change (pack s (after n P x i)).length ≤ _
      rw [pack,pairWords_length,pairWords_length,(fields n P x i).1,(fields n P x i).2,
        Countdown.width,List.length_singleton]
      have := h x
      omega)
  apply (z.map (secondWord_polyTime.comp secondWord_polyTime)).change
  intro x
  rw [Function.comp_apply,pack,secondWord_pair,secondWord_pair]
  rfl

end Search

theorem Space.existsWord {X : Type} {s : X → Word} (n : X → ℕ) (P : X → Word → Bool)
    (sz : Space s (fun x => ones (n x)))
    (test : Space (fun q : X × Word => pairWords (s q.1) q.2) (fun q => [P q.1 q.2])) :
    ∃ f : X → Bool, Space s (fun x => [f x]) ∧
      ∀ x, f x = true ↔ ∃ w : Word, w.length = n x ∧ P x w = true :=
  ⟨Search.result n P,Search.result_space n P test sz,Search.result_ok n P⟩

#print axioms Space.existsWord
end Bridge.Workspace
