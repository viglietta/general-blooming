import CompileLine
namespace FiniteDrawing.Compile
open Sweep
variable {A B V : Type} {n : ℕ}

def atoms : Test A → List A
  | .bot => []
  | .atom i _ => [i]
  | .neg p => atoms p
  | .both p q | .either p q => atoms p ++ atoms q

def decorate (l : List A) : (p : Test A) → (∀ i ∈ atoms p, i ∈ l) → Test {i // i ∈ l}
  | .bot, _ => .bot
  | .atom i k, h => .atom ⟨i,h i (by simp [atoms])⟩ k
  | .neg p, h => .neg (decorate l p h)
  | .both p q, h => .both (decorate l p fun i hi => h i (List.mem_append_left _ hi))
      (decorate l q fun i hi => h i (List.mem_append_right _ hi))
  | .either p q, h => .either (decorate l p fun i hi => h i (List.mem_append_left _ hi))
      (decorate l q fun i hi => h i (List.mem_append_right _ hi))

theorem deco_ok (l : List A) (p : Test A) (h : ∀ i ∈ atoms p, i ∈ l) (v : A → ℝ) :
    holds (fun i : {i // i ∈ l} => v i.val) (decorate l p h) ↔ holds v p := by
  induction p with
  | bot | atom => rfl
  | neg p ih => exact not_congr (ih h)
  | both p q a b => exact and_congr (a _) (b _)
  | either p q a b => exact or_congr (a _) (b _)

def mapTest (u : A → B) (p : Test A) := Test.subst (fun i k => .atom (u i) k) p
theorem map_ok (u : A → B) (p : Test A) (v : B → ℝ) :
    holds v (mapTest u p) ↔ holds (fun i => v (u i)) p :=
  Test.eval_subst p fun _ _ => Iff.rfl

def minor (p q : Line V (n+1)) : Line V n :=
  (q.tail.times p.lead).sub (p.tail.times q.lead)

def emit (f : A → Line V (n+1)) : Test.Term A → Line V n
  | .slope i => .const (f i).lead
  | .offset i => (f i).tail
  | .opposite i => .const (f i).lead.opp
  | .minor i j => minor (f i) (f j)
  | .scaled i j => (minor (f i) (f j)).times (f i).lead

def step (p : Block V (n+1)) : Block V n :=
  mapTest (emit Subtype.val) (Test.sweep (decorate (atoms p) p (fun _ h => h)) (atoms p).attach)

theorem step_ok (z : V → ℝ) (w : Env n) (p : Block V (n+1)) :
    holds (Line.ev z w) (step p) ↔ ∃ t, holds (Line.ev z (Fin.cons t w)) p := by
  let I := {i // i ∈ atoms p}
  let a := fun i : I => Poly.ev z i.val.lead
  let b := fun i : I => Line.ev z w i.val.tail
  have : Finite I := (List.finite_toSet (atoms p)).to_subtype
  have e : (fun i : Test.Term I => Line.ev z w (emit Subtype.val i)) = Test.value a b := by
    funext i
    cases i <;> simp [emit,minor,Test.value,a,b,det]
  unfold step
  rw [map_ok,e]
  apply (Test.correct a b _ _ (fun i => List.mem_attach _ i)).trans
  apply exists_congr
  intro t
  have r := deco_ok (atoms p) p (fun _ k => k) (Line.ev z (Fin.cons t w))
  simp only [Line.split] at r
  exact r

def project : (k : ℕ) → Block V k → QF V
  | 0,p => mapTest Line.base p
  | k+1,p => project k (step p)
def forallBlock (p : Block V n) := Test.neg (project n (.neg p))

theorem project_ok (z : V → ℝ) (p : Block V n) :
    holds (Poly.ev z) (project n p) ↔ ∃ w : Env n, holds (Line.ev z w) p := by
  induction n with
  | zero =>
    rw [project,map_ok]
    have e (w : Env 0) : Line.ev z w = fun i => Poly.ev z i.base := by
      funext i
      simp [Line.ev]
    simp [e]
  | succ n ih =>
    rw [project,ih]
    simp only [step_ok]
    constructor
    · rintro ⟨w,t,h⟩
      exact ⟨Fin.cons t w,h⟩
    · rintro ⟨w,h⟩
      refine ⟨Fin.tail w,w 0,?_⟩
      simpa using h

@[simp] theorem forall_ok (z : V → ℝ) (p : Block V n) :
    holds (Poly.ev z) (forallBlock p) ↔ ∀ w : Env n, holds (Line.ev z w) p := by
  simp [forallBlock,project_ok]

#print axioms forall_ok
end FiniteDrawing.Compile
