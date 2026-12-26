import SolverShellShiftGuard

noncomputable section
namespace FreeNet.Distributed.Twelve.ShellScale.Code.Count
open Complexity Bridge.Emit
open ConvexUnfolding.SectionF.RegisteredListFold (encodeList)
open FiniteDrawing.Compile.Serial (Computes)
open scoped Classical
set_option maxHeartbeats 350000

private theorem tally_eq {A : Type} (p : A → Prop) [DecidablePred p] (l : List A) :
    l.flatMap (fun i => if p i then [true] else []) = ones (l.filter p).length := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    by_cases h : p i
    · simp [h,ih,ones,List.replicate_succ]
    · simp [h,ih]

private theorem tally_place {A : Type} [Fintype A] (key : A → ℕ) (i : A)
    (l : List A) (hn : l.Nodup) (hc : ∀ a, a ∈ l) :
    l.flatMap (fun j => if key j ≤ key i then [true] else []) = ones (place key i) := by
  have e : l.toFinset = Finset.univ := by ext j; simp [hc]
  rw [place,← e,List.filter_toFinset,List.toFinset_card_of_nodup (hn.filter _)]
  exact tally_eq (fun j => key j ≤ key i) l

variable {Ω : Type} {s : Ω → Word} {A : Ω → Type} {c : ∀ x, A x → Word}
  {l : ∀ x, List (A x)} {key : ∀ x, A x → ℕ} {i : ∀ x, A x}

theorem rank [∀ x, Fintype (A x)]
    (enumerate : Computes s (fun x => encodeList ((l x).map (c x))))
    (hn : ∀ x, (l x).Nodup) (hc : ∀ x j, j ∈ l x)
    (allKeys : Count (Computes.extend s c) (fun y => key y.1 y.2))
    (target : Count s (fun x => key x (i x))) :
    Count s (fun x => place (key x) (i x)) := by
  have test := isZero
    (P:=fun y : Sigma A => key y.1 y.2 ≤ key y.1 (i y.1))
    (Count.sub allKeys (target.weaken c))
    (fun _ => Nat.sub_eq_zero_iff_le.symm)
  have t : Computes (Computes.extend s c)
      (fun y => if key y.1 y.2 ≤ key y.1 (i y.1) then [true] else []) := by
    apply (test.choose (Computes.const _ [true]) (Computes.const _ [])).change
    intro y
    simp [List.headD]
  have w := Computes.many (fun x j => if key x j ≤ key x (i x) then [true] else []) enumerate t
  exact w.change fun x => tally_place _ _ _ (hn x) (hc x)

#print axioms rank
end FreeNet.Distributed.Twelve.ShellScale.Code.Count
