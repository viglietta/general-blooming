import SolverGridDefs
import SolverRewriteSpace

namespace Bridge.Workspace.Grid
open Complexity Finset Rewrite
open Emit (ones)

variable {X : Type} {s : X → Word} {k D v : X → ℕ} {w f : X → ℕ → ℕ → ℤ}

theorem weight_space (hk : Short s k) (hd : Short s D) (hv : Short s v) :
    Short s (fun x => weight (k x) (digits (D x) (v x))) := by
  apply hk.boundedFold (hk.mul hd) (v := fun x i => weight i (digits (D x) (v x)))
    (fun x i a => a + digits (D x) (v x) i)
  · exact (Short.const s 0).change fun _ => by simp [weight]
  · intro Y u x i a ctx hi ha
    exact ha.add (digits_space (hd.lift x ctx) (hv.lift x ctx) hi)
  · exact fun x i => sum_range_succ _ _
  · intro x i hi
    calc
      _ ≤ ∑ _j ∈ range i, D x := sum_le_sum fun _ _ =>
        Nat.le_of_lt_succ (Nat.mod_lt _ (Nat.succ_pos _))
      _ = i * D x := by simp
      _ ≤ k x * D x := Nat.mul_le_mul_right _ hi

theorem exponent_space (hk : Space s (fun x => ones (k x))) (hd : Short s D) :
    FastPowers s (fun x _ => exponent (k x) (D x)) := by
  intro Y u x i v j ctx _ hv hj
  have d := hd.lift x ctx
  have test := (weight_space ((Short.ofUnary hk).lift x ctx) d hv).le_bit d
  apply (Short.cond test (digits_space d hv hj) (Short.const u 0)).change
  intro y
  simp [exponent]

theorem kernel_space (hk : Space s (fun x => ones (k x))) (hd : Short s D)
    (hw : Walk.Entries s w) : Walk.Entries s (fun x => kernel (k x) (D x) (w x)) := by
  intro Y u x a b ctx ha hb
  have entries : IntFamily u (fun y j => coeff (D (x y)) (w (x y))
      (digits (D (x y)) (a y) j) (digits (D (x y)) (b y) j)) := by
    intro Z t y j hy hj
    have h := ctx.lift y hy
    have d := hd.lift (x ∘ y) h
    exact coeff_space hd hw (x ∘ y) h
      (digits_space d (ha.lift y hy) hj) (digits_space d (hb.lift y hy) hj)
  exact entries.prod ((Short.ofUnary hk).lift x ctx)

theorem extract_space (hk : Space s (fun x => ones (k x))) (hd : Short s D)
    (hw : Walk.Entries s w) (hf : Walk.Entries s f) :
    Walk.Entries s (fun x => extract (k x) (D x) (w x) (f x)) := by
  intro Y u x i v ctx hi hv
  have entries : IntFamily u (fun y j => f (x y) (i y) j *
      kernel (k (x y)) (D (x y)) (w (x y)) (v y) j) := by
    intro Z t y j hy hj
    have h := ctx.lift y hy
    exact (hf (x ∘ y) h (hi.lift y hy) hj).mul
      (kernel_space hk hd hw (x ∘ y) h (hv.lift y hy) hj)
  exact entries.sum ((hd.succ.radixPow hk).lift x ctx)

#print axioms weight_space
#print axioms exponent_space
#print axioms kernel_space
#print axioms extract_space
end Bridge.Workspace.Grid
