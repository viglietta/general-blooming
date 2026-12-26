import SolverTriangularSerialPair
import SolverShellShiftFlags
import SolverWingTier

noncomputable section
namespace TriangleTree.Comparisons.Wing
open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open FreeNet.Distributed.Twelve.ShellScale.Code
open Complexity Bridge.Emit
open FiniteDrawing.Compile.Serial (Computes)
open scoped Classical
set_option maxHeartbeats 550000
set_option synthInstance.maxSize 512

open Serial (Listed Layout labels list code nodup total)
variable {Ω : Type} {s : Ω → Word}
    {Y : Ω → Type} [∀ x, Layout (Y x)] [∀ x, Fintype (Y x)] [∀ x, SerialTag (Y x)]

private theorem uniqueCode {D : Type} [Layout D] (i : D) (l : List D) (h : l.Nodup) :
    l.flatMap (fun j => if j = i then code j else []) = if i ∈ l then code i else [] := by
  induction l with
  | nil => simp
  | cons a l t =>
    obtain ⟨u,v⟩ := List.nodup_cons.mp h
    rw [List.flatMap_cons,t v]
    by_cases e : a = i
    · subst a
      simp [u]
    · simp [e,Ne.symm e]

omit [∀ x, Fintype (Y x)] in
theorem recover (l : Listed s Y) (i : ∀ x, Y x)
    (t : Flag (Computes.extend s (labels Y)) (fun y => y.2 = i y.1)) :
    Computes s (fun x => code (i x)) := by
  have b : Computes (Computes.extend s (labels Y))
      (fun y => if y.2 = i y.1 then code y.2 else []) := by
    apply (t.run.choose (Computes.inner s (labels Y)) (Computes.const _ [])).change
    intro y
    by_cases e : y.2 = i y.1 <;> simp [e,List.headD]
  apply (Computes.many (c:=labels Y) (l:=fun x => list (Y x))
    (fun x j => if j = i x then code j else []) l.words b).change
  intro x
  exact (uniqueCode _ _ (nodup _)).trans (ite_eq_left (total _))

theorem tier_read (l : Listed s Y) (P : ∀ x, Y x → Prop)
    (t : Flag (Computes.extend s (labels Y)) (fun y => P y.1 y.2))
    {i : ∀ x, Y x} (u : Computes s (fun x => code (i x))) :
    Count s (fun x => (tier (P x) (i x)).val) := by
  have c := Computes.outer s (labels Y)
  have r := (l.lift Sigma.fst c).rank (i:=fun y => y.2) (Computes.inner s (labels Y))
  have b : Count (Computes.extend s (labels Y)) (fun y => tierCode (P y.1) y.2) :=
    Count.branch t.run r (Count.add (l.card.weaken (labels Y)) r)
  have w := l.words
  let Z : ∀ x, SerialTag (Y x) := fun x => tags (P x)
  have a := @Listed.mk Ω s Y _ Z w b
  exact @Listed.rank Ω s Y _ Z a _ i u

theorem tier_inverse (l : Listed s Y) (P : ∀ x, Y x → Prop)
    (t : Flag (Computes.extend s (labels Y)) (fun y => P y.1 y.2))
    {i : ∀ x, Y x} (u : Count s (fun x => (tier (P x) (i x)).val)) :
    Computes s (fun x => code (i x)) := by
  apply recover l i
  have c := Computes.outer s (labels Y)
  let Z := fun y : Sigma Y => Y y.1
  have e := t.lift (fun z : Sigma Z => ⟨z.1.1,z.2⟩)
    ((c.weaken (labels Z)).pair (Computes.inner _ (labels Z)))
  have d := tier_read (l.lift Sigma.fst c) (fun y => P y.1) e
    (i:=fun y => y.2) (Computes.inner s (labels Y))
  apply (Flag.eq d (u.weaken (labels Y))).iff
  intro y
  exact ⟨fun h => (tier (P y.1)).injective (Fin.ext h),
    fun h => congrArg (fun v => (tier (P y.1) v).val) h⟩

#print axioms tier_inverse

end TriangleTree.Comparisons.Wing
