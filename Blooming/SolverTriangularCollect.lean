import SolverTriangularGather

namespace Bridge.Workspace.Triangular.Menu
open Complexity
open Bridge.Emit (ones)
noncomputable section

variable {X : Type} {s : X → Word} {n i : X → ℕ}
    {m : ∀ x, Fin (n x) → Menu (i x)}

theorem collect (hn : Space s (fun x => ones (n x))) (pos : ∀ x, 0 < n x)
    (read : Read (r:=fun a : (x : X) × Fin (n x) => i a.1) (Polar.request s n) (fun a => m a.1 a.2)) :
    ∃ M : ∀ x, Menu (i x), Read s M ∧
      ∀ x z v, (M x).Root z v ↔ ∃ a, (m x a).Root z v := by
  obtain ⟨R,hR,bd⟩ := VectorRead.uniform hn (read.count.add read.degree)
  have size (x a) : (m x a).count ≤ R x := (Nat.le_add_right _ _).trans (bd x a)
  have deg (x a) : (m x a).deg ≤ R x := (Nat.le_add_left _ _).trans (bd x a)
  refine ⟨fun x => gather (pos x) (m x) (R x) (deg x),
    ⟨hR.mul (Short.ofUnary hn),hR,?_⟩,fun x _ _ => root_gather (size x)⟩
  intro Y t x j H g ctx hj hH hg
  let a (y : Y) : (q : X) × Fin (n q) := ⟨x y,pick (pos (x y)) (j y)⟩
  have dim := hn.lift x ctx
  have arg : Space t (fun y => Polar.request s n (a y)) :=
    ctx.pair (Space.onesOfShort (hj.rem (Short.ofUnary dim)) dim (fun y => (a y).2.isLt.le))
  have q := hj.div (Short.ofUnary dim)
  have ok := q.lt_bit (read.count.lift a arg)
  apply (ExactInt.cond ok (read.sample a arg q hH hg) (ExactInt.const t 0)).change
  intro y
  by_cases h : j y/n (x y) < (m (x y) (pick (pos (x y)) (j y))).count <;>
    simp [gather,a,h]

#print axioms collect
end
end Bridge.Workspace.Triangular.Menu
