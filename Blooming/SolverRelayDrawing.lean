import SolverRelayAssemble
import SolverContactRadiusDrawing

namespace Bridge.Workspace.Relay
open Complexity ConvexUnfolding GateInit FiniteDrawing.FiniteZero Set
open SectionTerms (locus)
open Emit (ones)
open scoped Classical
noncomputable section

theorem compact_path (jet : JetLaws) (joint : JointLaws) : ContactRadius.CompactPath := by
  intro X s n P a b hn hp comp l r ha hb
  let pos x := 0 < n x
  have test := (Short.const s 0).lt_bit (Short.ofUnary hn)
  refine Descent.Family.where_true (p:=pos) test ?_ (Space.poly (const_poly [true])) ?_
  · let x := Subtype.val (p:=pos)
    have first : VectorRead (n:=n ∘ x) (s ∘ x) (fun y => a (x y)) :=
      fun y i e hi => l (x ∘ y) i e hi
    have last : VectorRead (n:=n ∘ x) (s ∘ x) (fun y => b (x y)) :=
      fun y i e hi => r (x ∘ y) i e hi
    have h := hn.pull x
    have f := hp.pull x
    obtain ⟨T,read,ok⟩ := Tables.build (n:=n ∘ x) (P:=P ∘ x) (a:=fun y => a (x y))
      (b:=fun y => b (x y)) jet joint h f (fun y => comp (x y)) first last
    exact Tables.search (n:=n ∘ x) (P:=P ∘ x) (a:=fun y => a (x y)) (b:=fun y => b (x y))
      h f (fun y => y.property) (fun y => comp (x y)) first last
      (fun y => ha (x y)) (fun y => hb (x y)) read ok
  · intro x no
    have e : a x = b x := by
      funext i
      exact (no (lt_of_le_of_lt (Nat.zero_le _) i.isLt)).elim
    have path : JoinedIn (locus (n x) (P x)) (a x) (b x) := by
      rw [e]
      exact ⟨Path.refl _,fun _ => hb x⟩
    rw [decide_eq_true path]

end
end Bridge.Workspace.Relay

namespace FiniteDrawing.Compile
open Complexity Occurrence SaddleShell Bridge.TapeSpace Bridge.Workspace.Relay

theorem membership_from_local (jet : JetLaws) (joint : JointLaws) (r : ContactPolicy) (s : Bool) :
    InPSPACE (Affine.onWord r s) :=
  membership_from_compact (compact_path jet joint) r s

#print axioms membership_from_local
end FiniteDrawing.Compile
