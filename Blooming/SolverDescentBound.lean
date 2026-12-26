import SolverDescentRow

namespace Bridge.Workspace.Descent.Family
open Complexity SourceSpace ConvexUnfolding GateInit
open Emit (ones ones_length)
noncomputable section

variable {A X : Type} {F : Family A X} {g : ∀ a, F.Step a}
variable {s : X → Word} {m : X → ℕ}

theorem budget (h : F.Fast g) (room : Space s (fun x => ones (m x)))
    (le : ∀ a, (F.code a).length ≤ m (F.input a)) :
    ∃ b : X → ℕ, Space s (fun x => ones (b x)) ∧
      (∀ a, (F.code a).length ≤ b (F.input a)) ∧
      ∀ a, (row g a).width ≤ b (F.input a) := by
  obtain ⟨c,k,lim⟩ := (width h).length
  have big : Space s (fun x => ones (powerBound c k (m x))) :=
    (room.map (Short.unary_power c k)).change fun _ => by rw [ones_length]
  refine ⟨_,room.unaryAdd big,fun a => (le a).trans (Nat.le_add_right _ _),fun a => ?_⟩
  have val := lim a
  rw [ones_length] at val
  exact (val.trans (powerBound_mono c k (le a))).trans (Nat.le_add_left _ _)

def network (g : ∀ a, F.Step a) (b : X → ℕ)
    (le : ∀ a, (F.code a).length ≤ b (F.input a))
    (bw : ∀ a, (row g a).width ≤ b (F.input a)) : Network A where
  code := F.code
  value := F.value
  rank := F.rank
  width := fun a => (row g a).width
  cap := fun a => b (F.input a)
  src := fun a => (row g a).src
  dst := fun a => (row g a).dst
  call := fun a => (row g a).call
  used := le
  size := bw
  smaller := smaller g
  keep := fun a i j h => (congrArg b (keep g a i j h)).le
  reach := rule g

theorem effective (h : F.Fast g) {b : X → ℕ}
    (le : ∀ a, (F.code a).length ≤ b (F.input a))
    (bw : ∀ a, (row g a).width ≤ b (F.input a)) :
    Network.Effective (network g b le bw) := by
  refine ⟨width h,src h,dst h,?_,h.bit,?_⟩
  · apply (Space.notDecide (P:=fun a => 0 < F.rank a) h.live).change
    intro a
    change [decide (¬0 < F.rank a)] = [decide (F.rank a = 0)]
    simp
  intro Y u a i j ctx hi hj
  let p y := 0 < F.rank (a y)
  change Space u (fun y => F.code ((row g (a y)).call (i y) (j y)))
  refine where_true (p:=p) (h.live.lift a ctx) ?_ (l:=fun y => F.code (a y)) ctx ?_
  · exact live_call h (fun y : Subtype p => ⟨a y.val,y.property⟩)
      (fun y => i y.val) (fun y => j y.val)
      (ctx.pull Subtype.val) (hi.pull Subtype.val) (hj.pull Subtype.val)
  · intro y e
    have eq : row g (a y) = (⟨0,decode 0 0,decode 0 0,fun _ _ => a y⟩ : Row A) := by
      rw [row,dite_eq_right e]
    suffices ∀ r : Row A, r = (⟨0,decode 0 0,decode 0 0,fun _ _ => a y⟩ : Row A) →
        ∀ l k, F.code (r.call l k) = F.code (a y) from this _ eq _ _
    rintro _ rfl l k
    rfl

#print axioms effective
end
end Bridge.Workspace.Descent.Family
