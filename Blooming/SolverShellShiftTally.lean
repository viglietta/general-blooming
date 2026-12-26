import SolverShellShiftHalf

noncomputable section
namespace FreeNet.Distributed.Twelve.ShellScale.Code
open Complexity ConvexUnfolding
open FiniteDrawing.Compile.Serial (Computes)
open FiniteDrawing.Compile.Indexed (ones_add)
open SectionF.RegisteredListFold (encodeList)
open Bridge.Emit (ones)
open DividerTree (Seed)
open scoped Classical
set_option maxHeartbeats 300000

variable {Ω : Type} {s : Ω → Word} {A : Ω → Type}
  {q : Ω → ℕ} {H : Type} {n m : Ω → ℕ}

namespace Count
theorem branch {P : Ω → Prop} [DecidablePred P]
    (b : Computes s (fun x => [decide (P x)])) (u : Count s n) (v : Count s m) :
    Count s (fun x => if P x then n x else m x) :=
  (b.choose u v).change fun x => by by_cases h : P x <;> simp [h,List.headD]

theorem eq (u : Count s n) (v : Count s m) :
    Computes s (fun x => [decide (n x = m x)]) :=
  isZero (P:=fun x => n x = m x) (deltaCost u v)
    (fun x => by unfold delta; omega)

theorem lt (u : Count s n) (v : Count s m) :
    Computes s (fun x => [decide (n x < m x)]) :=
  isZero (P:=fun x => n x < m x) (Count.sub (Count.add u (const s 1)) v)
    (fun x => by omega)

private theorem tally (l : List H) (f : H → ℕ) :
    l.flatMap (fun i => ones (f i)) = ones (l.map f).sum := by
  induction l with
  | nil => rfl
  | cons i l ih => rw [List.flatMap_cons,ih,List.map_cons,List.sum_cons,ones_add]

theorem many [∀ x, Fintype (A x)] {c : ∀ x, A x → Word} {l : ∀ x, List (A x)}
    (f : ∀ x, A x → ℕ)
    (ls : Computes s (fun x => encodeList ((l x).map (c x))))
    (hn : ∀ x, (l x).Nodup) (hc : ∀ x j, j ∈ l x)
    (t : Count (Computes.extend s c) (fun y => f y.1 y.2)) :
    Count s (fun x => ∑ i, f x i) := by
  apply (Computes.many (fun x i => ones (f x i)) ls t).change
  intro x
  have e : (l x).toFinset = Finset.univ := by ext i; simp [hc]
  simp only [tally,← List.sum_toFinset _ (hn x),e]

theorem finite (f : Ω → H → ℕ) (t : ∀ i, Count s (fun x => f x i)) (l : Finset H) :
    Count s (fun x => ∑ i ∈ l, f x i) := by
  induction l using Finset.induction_on with
  | empty => exact (const s 0).change fun _ => by simp
  | @insert i l h ih =>
    exact (Count.add (t i) ih).change fun x => by simp only [Finset.sum_insert h]

abbrev overFin (s : Ω → Word) (q : Ω → ℕ) := Computes.extend s (Computes.num (n:=q))

theorem finSum (f : ∀ x, Fin (q x) → ℕ) (u : Count s q)
    (t : Count (overFin s q) (fun y => f y.1 y.2)) :
    Count s (fun x => ∑ i, f x i) :=
  many f (Computes.range u) (fun _ => List.nodup_finRange _) (fun _ _ => List.mem_finRange _) t

theorem seedSum [Fintype H] (f : ∀ x, Seed (q x) H → ℕ) (u : Count s q)
    (a : ∀ i, Count s (fun x => f x (.inl i)))
    (b : ∀ c : Bool, Count (overFin s q) (fun y => f y.1 (.inr (y.2,c)))) :
    Count s (fun x => ∑ i, f x i) := by
  have h := finite (fun x i => f x (.inl i)) a Finset.univ
  have z := finSum (fun x i => f x (.inr (i,true)) + f x (.inr (i,false))) u
    (Count.add (b true) (b false))
  exact (Count.add h z).change fun x => by
    simp only [Seed,Fintype.sum_sum_type,Fintype.sum_prod_type,Fintype.sum_bool]

#print axioms seedSum
end Count
end FreeNet.Distributed.Twelve.ShellScale.Code
