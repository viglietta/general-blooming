import SolverRelayPrepare

namespace Bridge.Workspace.Relay.Profile
open Complexity ConvexUnfolding GateInit FiniteDrawing.FiniteZero Thom Set
open Triangular
open SectionTerms (locus)
open Emit (ones)
open scoped Classical
noncomputable section
variable {X : Type} {D : Data X} {s : X → Word} {B : X → ℕ}
    {F : Profile D} {z w : ∀ x, Fin (D.n x) → ℝ}

theorem decide_points (M : Machine D s B) (fast : Effective s F) (ok : ∀ a, F.Local a)
    (l : VectorRead s z) (r : VectorRead s w)
    (hz : ∀ x, z x ∈ locus (D.n x) (D.P x)) (hw : ∀ x, w x ∈ locus (D.n x) (D.P x))
    (tl : ∀ x, Menu.Trace (F.book x) (z x)) (tr : ∀ x, Menu.Trace (F.book x) (w x)) :
    Space s (fun x => [decide (JoinedIn (locus (D.n x) (D.P x)) (z x) (w x))]) := by
  obtain ⟨d,ready,fine⟩ := prepare M fast
  have hl (x : X) := (F.capture x).trace (tl x)
  have hr (x : X) := (F.capture x).trace (tr x)
  let init : X → Task D := fun x =>
    ⟨x,0,Nat.zero_le _,z x,w x,hz x,hw x,hl x,hr x,false,false⟩
  have off : Space s (fun _ => [false]) := Space.poly (const_poly [false])
  have left := M.codes.write (z:=z) id (Space.id _) M.dim hl l
  have right := M.codes.write (z:=w) id (Space.id _) M.dim hr r
  have seed : Space s (fun x => M.code (init x)) :=
    (Space.id s).pair ((Space.unaryConst s 0).pair (off.pair (off.pair (left.pair right))))
  apply (Machine.run ready init seed (fun _ => rfl)).change
  intro x
  simp only [List.cons.injEq,and_true]
  rw [Bool.eq_iff_iff,decide_eq_true_eq]
  constructor
  · exact fun h => sound d (init x) h
  · intro h
    exact complete ok fine (Good.initial (b:=init x) (m:=F.book) rfl rfl (tl x) (tr x) h)

#print axioms decide_points
end
end Bridge.Workspace.Relay.Profile
