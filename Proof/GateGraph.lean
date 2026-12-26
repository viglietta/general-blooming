import GateIteration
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

variable {m : ℕ}

def size (B : RelationOn m) :=
  (Finset.univ.filter (fun e : Fin m × Fin m => B e.1 e.2)).card

theorem stable (F : RelationOn m → RelationOn m) (R : RelationOn m)
    (w : RelationOn m → ℕ) (limit : ∀ B, w B ≤ m*m)
    (inc : ∀ B, F B ≠ B → w B < w (F B)) :
    F (evolve F R (m*m)) = evolve F R (m*m) := by
  have h (k : ℕ) : F (evolve F R k) = evolve F R k ∨ k ≤ w (evolve F R k) := by
    induction k with
    | zero => exact Or.inr (Nat.zero_le _)
    | succ k ih =>
      rw [evolve]
      by_cases e : F (evolve F R k) = evolve F R k
      · rw [e];exact .inl e
      exact .inr ((ih.resolve_left e).trans_lt (inc _ e))
  by_contra v
  exact (not_lt_of_ge (limit _)) (((h _).resolve_left v).trans_lt (inc _ v))

theorem bound (B : RelationOn m) : size B ≤ m*m := by
  unfold size
  exact (Finset.card_filter_le _ _).trans (by simp)

theorem bigger {B C : RelationOn m} (b : ∀ i j, B i j → C i j) (ne : C ≠ B) :
    size B < size C := by
  apply Finset.card_lt_card
  constructor
  · intro e he
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,b _ _ (Finset.mem_filter.mp he).2⟩
  intro h
  apply ne
  funext i j
  apply propext
  refine ⟨?_,b i j⟩
  intro g
  exact (Finset.mem_filter.mp (h (Finset.mem_filter.mpr ⟨Finset.mem_univ (i,j),g⟩))).2

def grow (B C : RelationOn m) : RelationOn m :=
  fun i j => C i j ∨ ∃ k, C i k ∧ B k j

theorem closure (B : RelationOn m) :
    evolve (grow B) Eq (m*m) = ReflTransGen B := by
  let R := evolve (grow B) Eq
  have h : grow B (R (m*m)) = R (m*m) :=
    stable _ _ size bound (fun _ => bigger (fun _ _ => Or.inl))
  have g (k : ℕ) (i j : Fin m) : R k i j → ReflTransGen B i j := by
    induction k generalizing j with
    | zero =>
      rintro rfl
      exact .refl
    | succ k ih =>
      rintro (u|⟨v,y,e⟩)
      · exact ih _ u
      exact (ih v y).tail e
  have d (k : ℕ) (i : Fin m) : R k i i := by
    induction k with
    | zero => exact rfl
    | succ _ ih => exact Or.inl ih
  funext i j
  apply propext
  refine ⟨g _ _ _,?_⟩
  intro p
  change R (m*m) i j
  induction p with
  | refl => exact d _ _
  | tail _ b ih =>
    rw [←h]
    exact .inr ⟨_,ih,b⟩

end ContinuousBlooming.Drawings.Integer.Gate
end
