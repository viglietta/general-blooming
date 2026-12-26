import SolverContactRadiusSingle
import SolverWalkProduct

namespace Bridge.Workspace.Envelope
open Complexity ConvexUnfolding FiniteDrawing.FiniteZero Thom
open Emit (ones)
noncomputable section

variable {X : Type} {s : X → Word} {k M N d : X → ℕ} {p : X → Poly} {c : X → Polar.Table}

theorem powers (hk : Space s (fun x => ones (k x))) (hM : Short s M)
    (hN : Short s N) (h : RootList s p d) (hc : Walk.Entries s c) :
    ∃ G : X → ℕ → Polar.Table, Walk.Sequence s G ∧
      ∀ x, ∀ A ≤ M x, Covers (k x) (M x) (N x)
        (width (k x) (M x) (N x) (d x)) (p x) (c x) A (G x A) := by
  have ctx := Countdown.first s
  have idx := Short.ofWord (Countdown.second s)
  have rows : Walk.Entries (Countdown.code s) (fun a => c a.1) := by
    intro Y u a i j ha hi hj
    exact hc (Prod.fst ∘ a) (ctx.lift a ha) hi hj
  obtain ⟨q,read,law⟩ := single (c:=fun a : X × Word => c a.1) (hk.lift Prod.fst ctx)
    (hM.lift Prod.fst ctx) (hN.lift Prod.fst ctx) (h.lift Prod.fst ctx) rows idx
  obtain ⟨w,hw,room⟩ := hM.succ.indexWidth
  let input (x : X) (A : ℕ) := (x,counter (w x) A)
  refine ⟨fun x A => q (input x A),?_,?_⟩
  · intro Y u x A i j hx hA hi hj
    exact read (fun y => input (x y) (A y)) (hx.pair (hA.field (hw.lift x hx))) hi hj
  · intro x A le
    have ok := law (input x A)
    have eq : Controller.value (input x A).2 = A :=
      counter_value ((Nat.lt_succ_of_le le).trans (room x))
    rw [eq] at ok
    exact ok

#print axioms powers
end
end Bridge.Workspace.Envelope
