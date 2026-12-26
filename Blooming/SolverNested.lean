import SolverStack
import SolverShortExtra
import SolverWalkTape

namespace Bridge.Workspace.Descent
open Complexity ConvexUnfolding GateInit
open Emit (ones)
noncomputable section

structure Plan (X : Type) where
  code : X → Word
  child : X → Bool → X
  gate : X → Bool → Bool → Bool
  result : X → Bool
  rank : X → ℕ
  room : X → ℕ
  rule : ∀ x, gate x (result (child x false)) (result (child x true)) = result x
  base : ∀ x, rank x = 0 → gate x false false = result x
  down : ∀ x b, rank (child x b) ≤ rank x - 1
  fits : ∀ x, (code x).length ≤ room x
  stays : ∀ x b, room (child x b) ≤ room x
  next : ∀ b, Space code (fun x => code (child x b))
  read : ∀ a b, Space code (fun x => [gate x a b])

namespace Plan
variable {X : Type} (p : Plan X)

def leaf (x : X) := [p.gate x false false]
def join (x : X) (a b : Word) := [p.gate x (a.headD false) (b.headD false)]

def run := Stack.eval p.leaf (fun x => p.child x false) (fun x => p.child x true) p.join

theorem correct (j : ℕ) (x : X) (le : p.rank x ≤ j) : p.run j x = [p.result x] := by
  induction j generalizing x with
  | zero =>
    change [p.gate x false false] = _
    rw [p.base x (by omega)]
  | succ j ih =>
    change p.join x (p.run j (p.child x false)) (p.run j (p.child x true)) = _
    have small (b : Bool) : p.rank (p.child x b) ≤ j := (p.down _ _).trans (by omega)
    rw [ih _ (small false),ih _ (small true),join,List.headD_cons,List.headD_cons,p.rule]

theorem join_space :
    Space (fun z : X × Word × Word => pairWords (p.code z.1) (pairWords z.2.1 z.2.2))
      (fun z => p.join z.1 z.2.1 z.2.2) := by
  let t := fun z : X × Word × Word => pairWords (p.code z.1) (pairWords z.2.1 z.2.2)
  have h : Space t (fun z => pairWords (p.code z.1) (pairWords z.2.1 z.2.2)) := Space.id _
  have l := h.sndField.fstField.map (Emit.head_poly polyTime_id)
  have r := h.sndField.sndField.map (Emit.head_poly polyTime_id)
  have val (a b : Bool) := (p.read a b).lift Prod.fst h.fstField
  apply (l.cond (r.cond (val true true) (val true false))
    (r.cond (val false true) (val false false))).change
  intro z
  cases a : z.2.1.headD false <;> cases b : z.2.2.headD false <;> simp only [join,a,b,Bool.false_eq_true,ite_false,ite_true]

theorem space {Y : Type} {u : Y → Word} (x : Y → X) (depth : Y → ℕ)
    (hx : Space u (fun y => p.code (x y))) (hd : Space u (fun y => ones (depth y)))
    (high : ∀ y, p.rank (x y) ≤ depth y)
    {B : ℕ → ℕ} (poly : PolynomialBound B)
    (budget : ∀ y, p.room (x y) ≤ B (u y).length) :
    Space u (fun y => [p.result (x y)]) := by
  have h := Stack.spaceWith p.code p.leaf (fun x => p.child x false)
    (fun x => p.child x true) p.join (p.read false false) (p.next false) (p.next true)
    p.join_space x depth hx hd
    (fun y n z => p.rank z ≤ n ∧ p.room z ≤ p.room (x y))
    (fun y => ⟨high y,le_rfl⟩)
    (fun _ n z h => ⟨(p.down z false).trans (Nat.sub_le_iff_le_add.mpr h.1),
      (p.stays z false).trans h.2⟩)
    (fun _ n z h => ⟨(p.down z true).trans (Nat.sub_le_iff_le_add.mpr h.1),
      (p.stays z true).trans h.2⟩)
    (poly.add (PolynomialBound.constant 1)) (by
      intro y n z ok
      refine ⟨(p.fits z).trans (ok.2.trans ((budget y).trans (Nat.le_add_right _ _))),?_⟩
      change (p.run n z).length ≤ B (u y).length + 1
      rw [p.correct _ _ ok.1]
      exact Nat.le_add_left _ _)
  exact h.change fun y => p.correct _ _ (high y)

#print axioms space
end Plan
end
end Bridge.Workspace.Descent
