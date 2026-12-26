import SolverEmbed
import SolverRewritePoly

namespace FiniteDrawing.FiniteZero.Reciprocal
open Signs LeanCanny.ETR Bridge.Workspace Complexity
open Bridge.Emit (ones)

variable {X : Type} {s : X → Word} {n L : X → ℕ} {f : X → Formula}
    {e : X → Rewrite.Powers} {c : X → Rewrite.Coefs}

theorem indexed_equation
    (hk : Space s (fun x => ones (n x+(tests (f x)).length)))
    (hd : Short s (fun x => 2*limit (f x))) (hl : Short s L)
    (he : Rewrite.FastPowers s e) (hc : Walk.Entries s c)
    (ex : ∀ x, Expands (n x) (f x) (L x) (e x) (c x))
    (deg : ∀ x, ∀ j < n x+(tests (f x)).length, ∀ t < L x,
      Rewrite.weight (n x+(tests (f x)).length) (e x j t) ≤ 2*limit (f x))
    (i : ∀ x, Index (n x) (f x)) (hi : Short s (fun x => slot (n x) (f x) (i x))) :
    ∃ g, IntFamily s g ∧ ∀ x,
      (∃ b : Fin (orderBound (n x) (f x)+1), g x b.val ≠ 0) ∧
      ∀ z ∈ sampleSet (n x) (f x), (∑ b : Fin (orderBound (n x) (f x)+1),
        (g x b.val : ℝ) * (z (i x))^b.val) = 0 := by
  obtain ⟨g,hg,eq⟩ := Rewrite.eliminant (e:=e) (c:=c) hk hd hl hi
    (fun x => slot_lt _ _ (i x)) he hc deg
  refine ⟨g,hg,fun x => ⟨(eq x).1,fun z hz => ?_⟩⟩
  have v := (eq x).2 _ (embed_sample _ _ (ex x) z hz)
  rw [env_slot] at v
  exact v

#print axioms indexed_equation
end FiniteDrawing.FiniteZero.Reciprocal
