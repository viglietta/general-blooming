import SolverDescentBound

namespace Bridge.Workspace.Descent.Family
open Complexity
open Emit (ones)
noncomputable section

variable {A X : Type} {F : Family A X} {g : ∀ a, F.Step a}
variable {s : X → Word} {m k : X → ℕ}

theorem solve (h : F.Fast g) (init : X → A) (ctx : Space s (fun x => F.code (init x)))
    (ident : ∀ x, F.input (init x) = x)
    (room : Space s (fun x => ones (m x))) (le : ∀ a, (F.code a).length ≤ m (F.input a))
    (depth : Space s (fun x => ones (k x))) (lim : ∀ x, F.rank (init x) ≤ k x) :
    Space s (fun x => [F.value (init x)]) := by
  obtain ⟨b,hb,code,width⟩ := budget h room le
  exact Network.solve (x:=init) (effective h code width) ctx depth hb lim (fun x =>
    show b (F.input (init x)) ≤ b x from (congrArg b (ident x)).le)

#print axioms solve
end
end Bridge.Workspace.Descent.Family
