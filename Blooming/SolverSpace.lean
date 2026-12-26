import CompileContext
import CompileSpace

namespace Bridge.Workspace
open Complexity ConvexUnfolding GateInit
open Emit (tail_poly head_poly)
open SectionE.RegisteredPairMaps

inductive Run (step : Word → Word) (n : ℕ) : Word → Word → Prop where
  | done {x y : Word} (small : x.length ≤ n) (result : y.length ≤ n)
      (out : step x = true :: y) : Run step n x y
  | next {x y z : Word} (small : x.length ≤ n) (out : step x = false :: y)
      (rest : Run step n y z) : Run step n x z

variable {step : Word → Word} {n m : ℕ} {x y : Word}

theorem Run.output (h : Run step n x y) : y.length ≤ n := by
  induction h with
  | done _ h _ => exact h
  | next _ _ _ h => exact h

theorem Run.raise (h : Run step n x y) (le : n ≤ m) : Run step m x y := by
  induction h with
  | done a b e => exact .done (a.trans le) (b.trans le) e
  | next a e _ ih => exact .next (a.trans le) e ih

def Space {X : Type} (s f : X → Word) :=
  ∃ init step : Word → Word, ∃ c k : ℕ, PolyTime init ∧ PolyTime step ∧
    ∀ x, Run step (powerBound c k (s x).length) (init (s x)) (f x)

variable {X : Type} {s f g : X → Word}
theorem certify {init step : Word → Word} {size : ℕ → ℕ} (a : PolyTime init)
    (b : PolyTime step) (p : PolynomialBound size)
    (h : ∀ x, Run step (size (s x).length) (init (s x)) (f x)) : Space s f := by
  obtain ⟨c,k,le⟩ := p
  exact ⟨init,step,c,k,a,b,fun x => (h x).raise (le _)⟩

theorem Space.length (a : Space s f) :
    ∃ c k, ∀ x, (f x).length ≤ powerBound c k (s x).length := by
  obtain ⟨_,_,c,k,_,_,h⟩ := a
  exact ⟨c,k,fun x => (h x).output⟩

theorem Space.change (a : Space s f) (h : ∀ x, f x = g x) : Space s g := (funext h) ▸ a

theorem Space.fast (a : FiniteDrawing.Compile.Serial.Computes s f) : Space s f := by
  obtain ⟨z,h,e⟩ := a
  obtain ⟨c,k,b⟩ := polyTime_output_length h
  refine ⟨z,fun w => true::w,c,k,h,cat_poly (const_poly [true]) polyTime_id,fun x => ?_⟩
  rw [← e]
  exact .done (b _) (b _) rfl
theorem Space.poly {v : Word → Word} (a : PolyTime v) : Space s (fun x => v (s x)) :=
  .fast ⟨v,a,fun _ => rfl⟩
theorem Space.id (s : X → Word) : Space s s := .poly polyTime_id
theorem Space.pull {Y : Type} (a : Space s f) (w : Y → X) :
    Space (fun y => s (w y)) (fun y => f (w y)) := by
  obtain ⟨i,t,c,k,hi,ht,h⟩ := a
  exact ⟨i,t,c,k,hi,ht,fun y => h (w y)⟩

#print axioms Space.fast
end Bridge.Workspace
