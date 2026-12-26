import SolverGridSample
import SolverWeightFamily
import SolverGridSpace

namespace FiniteDrawing.FiniteZero.Reciprocal
open Signs LeanCanny.ETR Bridge.Workspace Complexity
open Bridge.Emit (ones)

variable {X : Type} {s : X → Word} {n : X → ℕ} {f : X → Formula}
    {F : X → ℕ → ℕ → ℤ}

theorem equation_of_values
    (hk : Space s (fun x => ones (n x+(tests (f x)).length)))
    (hd : Short s (fun x => 2*limit (f x)))
    (data : Walk.Entries s F) (ok : ∀ x, GridValues (n x) (f x) (F x))
    (i : ∀ x, Index (n x) (f x)) (hi : Short s (fun x => slot (n x) (f x) (i x))) :
    ∃ g, IntFamily s g ∧ ∀ x,
      (∃ b : Fin (orderBound (n x) (f x)+1), g x b.val ≠ 0) ∧
      ∀ z ∈ sampleSet (n x) (f x), (∑ b : Fin (orderBound (n x) (f x)+1),
        (g x b.val : ℝ) * (z (i x))^b.val) = 0 := by
  let k := fun x => n x+(tests (f x)).length
  let D := fun x => 2*limit (f x)
  obtain ⟨w,hw,mom⟩ := Grid.family hd
  let e := fun x (_ : ℕ) => Grid.exponent (k x) (D x)
  let c := fun x => Grid.extract (k x) (D x) (w x) (F x)
  have he : Rewrite.FastPowers s e := Grid.exponent_space hk hd
  have hc : Walk.Entries s c := Grid.extract_space (w:=w) (f:=F) hk hd hw data
  obtain ⟨g,hg,eq⟩ := Rewrite.eliminant (e:=e) (c:=c) hk hd (hd.succ.radixPow hk) hi
    (fun x => slot_lt _ _ (i x)) he hc (fun _ _ _ _ _ => Grid.exponent_weight _ _ _)
  refine ⟨g,hg,fun x => ⟨(eq x).1,fun z hz => ?_⟩⟩
  have v := (eq x).2 _ (embed_grid _ _ (mom x) (ok x) z hz)
  rw [env_slot] at v
  exact v

#print axioms equation_of_values
end FiniteDrawing.FiniteZero.Reciprocal
