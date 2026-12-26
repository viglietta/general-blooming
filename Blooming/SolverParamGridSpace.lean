import SolverParamGrid

namespace Bridge.Workspace.Param
open Complexity LeanCanny.ETR Rewrite Finset
open Emit (ones)
noncomputable section

def ReadRHS {X : Type} (s : X → Word) (rhs : X → ℕ → Term) : Prop :=
  ∀ {Y : Type} {u : Y → Word} (x : Y → X) {i : Y → ℕ},
    Space u (fun y => s (x y)) → Short u i →
      Space u (fun y => (rhs (x y) (i y)).toData.toBits)

variable {X : Type} {s : X → Word} {k n D : X → ℕ} {rhs : X → ℕ → Term}
    {w : X → Coefs}

namespace Interp

theorem param_space (hk : Space s (fun x => ones (k x)))
    (hn : Space s (fun x => ones (n x))) (hd : Short s D) :
    FastPowers s (fun x => param (k x) (n x) (D x)) :=
  Grid.exponent_space (hk.unaryAdd hn) hd

theorem spatial_space (hk : Space s (fun x => ones (k x)))
    (hn : Space s (fun x => ones (n x))) (hd : Short s D) :
    FastPowers s (fun x => spatial (k x) (n x) (D x)) := by
  intro Y u x i v j ctx hi hv hj
  exact Grid.exponent_space (hk.unaryAdd hn) hd x ctx hi hv (((Short.ofUnary hk).lift x ctx).add hj)

theorem sample_space (hk : Space s (fun x => ones (k x)))
    (hn : Space s (fun x => ones (n x))) (hd : Short s D) (read : ReadRHS s rhs) :
    Walk.Entries s (fun x => sample (k x) (n x) (D x) (rhs x)) := by
  intro Y u x i v ctx hi hv
  exact ReadTerm.term_space (p:=fun y => rhs (x y) (i y)) (read x ctx hi)
    (z:=fun y => Jet.coordinate (k (x y) + n (x y)) (D (x y)) (v y))
    (Jet.coordinate_space ((Short.ofUnary (hk.unaryAdd hn)).lift x ctx) (hd.lift x ctx) hv)

theorem mult_space (hk : Space s (fun x => ones (k x)))
    (hn : Space s (fun x => ones (n x))) (hd : Short s D) (hw : Walk.Entries s w) :
    ExactInt s (fun x => mult (k x) (n x) (D x) (w x)) :=
  (Grid.scale_space hd hw).pow (Short.ofUnary (hk.unaryAdd hn))

theorem spatial_weight (k n D i v : ℕ) :
    weight n (spatial k n D i v) =
      if weight (k+n) (digits D v) ≤ D then
        weight (k+n) (digits D v) - weight k (digits D v) else 0 := by
  unfold spatial Grid.exponent
  split
  · rw [weight,weight,weight,sum_range_add,Nat.add_sub_cancel_left]
  · simp [weight]

theorem weight_space {i v : X → ℕ} (hk : Short s k) (hn : Short s n) (hd : Short s D)
    (hv : Short s v) :
    Short s (fun x => weight (n x) (spatial (k x) (n x) (D x) (i x) (v x))) := by
  have all := Grid.weight_space (hk.add hn) hd hv
  have tail := all.sub (Grid.weight_space hk hd hv)
  apply (Short.cond (all.le_bit hd) tail (Short.const s 0)).change
  intro x
  simp [spatial_weight]

theorem coefficients_space (hk : Space s (fun x => ones (k x)))
    (hn : Space s (fun x => ones (n x))) (hd : Short s D) (hw : Walk.Entries s w)
    (read : ReadRHS s rhs) :
    Walk.Entries s (fun x => coefficients (k x) (n x) (D x) (w x) (rhs x)) := by
  intro Y u x i v ctx hi hv
  have base := Grid.extract_space (hk.unaryAdd hn) hd hw
    (f:=fun x => sample (k x) (n x) (D x) (rhs x))
    (sample_space hk hn hd read) x ctx hi hv
  have wt := weight_space (i:=i) ((Short.ofUnary hk).lift x ctx)
    ((Short.ofUnary hn).lift x ctx) (hd.lift x ctx) hv
  have factor := (mult_space hk hn hd hw).lift x ctx
  exact base.mul (factor.pow ((hd.lift x ctx).sub wt))

end Interp

theorem grid (hk : Space s (fun x => ones (k x)))
    (hn : Space s (fun x => ones (n x))) (hd : Short s D) (read : ReadRHS s rhs)
    (degree : ∀ a, ∀ i < n a, FiniteDrawing.FiniteZero.Degree (D a)
      (fun z : Fin (k a+n a) → ℝ => (rhs a i).eval (Formula.extend z))) :
    ∃ (p e : X → Powers) (c : X → Coefs) (A : X → ℤ),
      FastPowers s p ∧ FastPowers s e ∧ Walk.Entries s c ∧ ExactInt s A ∧
      (∀ a, 0 < A a) ∧
      (∀ a, Degree (k a) (n a) (D a) (D a) ((D a+1)^(k a+n a)) (p a) (e a)) ∧
      ∀ a (T x : ℕ → ℝ),
        (∀ i < n a, x i ^ (D a+1) = (rhs a i).eval (concat (k a) (n a) T x)) →
        Solves (k a) (n a) (D a) ((D a+1)^(k a+n a)) (p a) (e a) (c a)
          T (fun i => (A a : ℝ) * x i) := by
  obtain ⟨w,hw,mom⟩ := Grid.family hd
  exact ⟨fun x => Interp.param (k x) (n x) (D x),
    fun x => Interp.spatial (k x) (n x) (D x),
    fun x => Interp.coefficients (k x) (n x) (D x) (w x) (rhs x),
    fun x => Interp.mult (k x) (n x) (D x) (w x),
    Interp.param_space hk hn hd,Interp.spatial_space hk hn hd,
    Interp.coefficients_space hk hn hd hw read,Interp.mult_space hk hn hd hw,
    fun x => pow_pos (Grid.scale_pos (mom x)) _,
    fun x => Interp.degree _ _ _,fun a => Interp.solves (mom a) (rhs a) (degree a)⟩

end
#print axioms grid
end Bridge.Workspace.Param
