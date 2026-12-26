import GateMatrix
noncomputable section
namespace ContinuousBlooming.Drawings.Integer.Gate
open SaddleShell FiniteDrawing
open scoped Classical
set_option maxHeartbeats 500000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 100000
open Complexity
open Bridge.Emit (ones)
open FreeNet.Distributed.Twelve.ShellScale.Code (Flag Count)
open FiniteDrawing.Compile.Serial (Computes)
open Triangles (solid)
variable {X Y : Type} {s : X → Word} {t : Y → Word} {n : X → ℕ}

open ConvexUnfolding
open SectionF.RegisteredIteration SectionF.RegisteredListFold
open SectionI.Reg (budgetedW budgetedW_spec budgetedW_polyTime)
open SectionE.RegisteredPairMaps
open FreeNet.Distributed.Twelve.ShellScale.Code (encodeMap)


open Relation
variable {A : ∀ x, RelationOn (n x)}

def evolve {m : ℕ} (F : RelationOn m → RelationOn m) (R : RelationOn m) :
    ℕ → RelationOn m
  | 0 => R
  | t+1 => F (evolve F R t)

theorem iterate {k : X → ℕ} (u : Count s n) (c : Count s k) (a : Test s A)
    (F : ∀ x, RelationOn (n x) → RelationOn (n x))
    (step : ∀ {Y : Type} {t : Y → Word} (v : Y → X) (B : ∀ y, RelationOn (n (v y))),
      Computes t (fun y => s (v y)) → Test t B → Test t (fun y => F (v y) (B y))) :
    Test s (fun x => evolve (F x) (A x) (k x)) := by
  let Z := Σ x, RelationOn (n x)
  let key (x : X) (B : RelationOn (n x)) := pairWords (s x) (encodeRel B)
  let w := fun z : Z => key z.1 z.2
  have r : Computes w (fun z => pairWords (s z.1) (encodeRel z.2)) := Computes.source w
  have b0 : Test w (fun z => F z.1 z.2) := by
    apply step (Y:=Z) Sigma.fst (fun z => z.2) r.fst
    exact scan r.snd
  have p := Test.write (A:=fun z : Z => F z.1 z.2) b0 (u.lift Sigma.fst r.fst)
  obtain ⟨f,b,o⟩ := r.fst.pair p
  have run (x : X) (j : ℕ) :
      iter f j (key x (A x)) = key x (evolve (F x) (A x) j) := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [iter_succ_outer,ih]
      exact o ⟨x,evolve (F x) (A x) j⟩
  have start : Computes s (fun x => key x (A x)) := (Computes.source s).pair (a.write u)
  have z := ((start.pair start).pair c).map (budgetedW_polyTime f b)
  have g : Computes s (fun x => key x (evolve (F x) (A x) (k x))) := by
    apply z.change
    intro x
    rw [budgetedW_spec,Bridge.Emit.ones_length,run]
    intro j _
    rw [←iter_succ_outer f j,run]
    simp only [key,Complexity.pairWords_length,length_eq,le_refl]
  exact @scan _ _ _ _ (Computes.snd (f:=s) (g:=fun x => encodeRel (evolve (F x) (A x) (k x))) g)

#print axioms iterate
end ContinuousBlooming.Drawings.Integer.Gate
end
