import SolverShellShiftTags
import SolverShellShiftPlaces

noncomputable section
namespace FreeNet.Distributed.Twelve.ShellScale.Code.Count
open Complexity
open ConvexUnfolding.SectionF.RegisteredListFold (encodeList)
open FiniteDrawing.Compile.Serial (Computes)
open scoped Classical
set_option maxHeartbeats 300000

variable {Ω : Type} {s : Ω → Word} {m n : Ω → ℕ}

theorem pairNat (a : Count s m) (b : Count s n) :
    Count s (fun x => Nat.pair (m x) (n x)) := by
  have u := Count.add (Count.mul b b) a
  have v := Count.add (Count.add (Count.mul a a) a) b
  have test := isZero (P:=fun x => n x ≤ m x) (Count.sub b a)
    (fun _ => Nat.sub_eq_zero_iff_le.symm)
  apply (test.choose v u).change
  intro x
  rcases lt_or_ge (m x) (n x) with h|h
  · simp [Nat.pair,h,not_le.mpr h,List.headD]
  · simp [Nat.pair,h,not_lt.mpr h,List.headD]

private theorem place_tag {A : Type} [Fintype A] [SerialTag A] (i : A) :
    place SerialTag.tag i = (SerialTag.rank i).val + 1 := by
  let t := @SerialTag.tag A _
  have e : Finset.univ.filter (fun j => t j ≤ t i) = insert i (SerialTag.lower i) := by
    ext j
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert,
      SerialTag.lower]
    constructor
    · intro h
      rcases h.eq_or_lt with g|g
      · exact .inl (SerialTag.inj g)
      · exact .inr g
    · rintro (rfl|h)
      · exact le_rfl
      · exact h.le
  have u : i ∉ SerialTag.lower i := by simp [SerialTag.lower]
  exact (congrArg Finset.card e).trans (Finset.card_insert_of_notMem u)

theorem dense {A : Ω → Type} [∀ x, Fintype (A x)] [∀ x, SerialTag (A x)]
    {c : ∀ x, A x → Word} {l : ∀ x, List (A x)} {i : ∀ x, A x}
    (enumerate : Computes s (fun x => encodeList ((l x).map (c x))))
    (hn : ∀ x, (l x).Nodup) (hc : ∀ x j, j ∈ l x)
    (allTags : Count (Computes.extend s c) (fun y => SerialTag.tag y.2))
    (target : Count s (fun x => SerialTag.tag (i x))) :
    Count s (fun x => (SerialTag.rank (i x)).val) := by
  have z := rank (i:=i) (key:=fun _ => SerialTag.tag) enumerate hn hc allTags target
  exact (Count.sub z (Count.const s 1)).change fun x => by
    simp only [place_tag,Nat.add_sub_cancel]

#print axioms pairNat
#print axioms dense
end FreeNet.Distributed.Twelve.ShellScale.Code.Count
