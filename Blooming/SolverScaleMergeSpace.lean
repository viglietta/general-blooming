import SolverScaleMerge
import SolverAxisFamily
import SolverCompanionGuard
import SolverRewriteSpace

namespace Bridge.Workspace.ScaleMerge
open Complexity Rewrite Finset
open Emit (ones)

variable {X : Type} {s : X → Word} {n D B E R : X → ℕ} {g : ∀ x, Fin (n x) → Polar.Table}
  {q : X → Polar.Table} {e : X → ℕ → ℕ → ℕ}

theorem length_space (hD : Short s D) (hB : Short s B) (hE : Short s E) (hR : Short s R) :
    Short s (fun x => length (D x) (B x) (E x) (R x)) :=
  (hD.succ.mul hB.succ).add (hR.mul hE.succ)

theorem parameter_space (hn : Short s n) (hB : Short s B) (hE : Short s E) :
    FastPowers s (fun x => parameter (n x) (B x) (E x)) := by
  intro Y u x i v j ctx hi hv _
  apply (Short.cond (hi.lt_bit (hn.lift x ctx))
    (hv.rem (hB.succ.lift x ctx)) (hv.rem (hE.succ.lift x ctx))).change
  intro y
  simp [parameter]

theorem spatial_space (hn : Short s n) (hD : Short s D) (hB : Short s B)
    (hE : Short s E) (hR : Short s R) (he : FastPowers s (fun x _ => e x)) :
    FastPowers s (fun x => spatial (n x) (D x) (B x) (E x) (R x) (e x)) := by
  intro Y u x i v j ctx hi hv hj
  have z := Short.const u 0
  have axis := Short.cond (hv.lt_bit ((hD.succ.mul hB.succ).lift x ctx))
    (unit_space hi (hv.div (hB.succ.lift x ctx)) hj) z
  have test := Short.cond (hv.lt_bit ((hR.mul hE.succ).lift x ctx))
    (Short.cond (hj.lt_bit (hn.lift x ctx)) (he x ctx hi (hv.div (hE.succ.lift x ctx)) hj) z) z
  apply (Short.cond (hi.lt_bit (hn.lift x ctx)) axis test).change
  intro y
  simp [spatial]

theorem coefficients_space (hn : Short s n) (hD : Short s D) (hB : Short s B)
    (hE : Short s E) (hR : Short s R) (hg : Param.AxisAccess s g) (hq : Walk.Entries s q) :
    Walk.Entries s (fun x => coefficients (D x) (B x) (E x) (R x) (g x) (q x)) := by
  intro Y u x i v ctx hi hv
  let valid (y : Y) := i y < n (x y)
  let idx (y : Subtype valid) : Fin (n (x y.val)) := ⟨i y.val,y.property⟩
  have check := hi.lt_bit (hn.lift x ctx)
  have b := hB.succ.lift x ctx
  have t := hE.succ.lift x ctx
  have row := hg (fun y : Subtype valid => x y.val) idx
    (ctx.pull Subtype.val) (hi.pull Subtype.val) id (Space.id _)
    ((hv.div b).pull Subtype.val) ((hv.rem b).pull Subtype.val)
  have live := ExactInt.whenTrue (p:=fun y => i y < n (x y)) check row
  have axis := ExactInt.cond (hv.lt_bit ((hD.succ.mul hB.succ).lift x ctx)) live (ExactInt.const u 0)
  have test := ExactInt.cond (hv.lt_bit ((hR.mul hE.succ).lift x ctx))
    (hq x ctx (hv.div t) (hv.rem t)) (ExactInt.const u 0)
  apply (ExactInt.cond check axis test).change
  intro y
  by_cases a : i y < n (x y) <;> simp [coefficients,a,idx]

theorem merge (hn : Space s (fun x => ones (n x))) (hD : Short s D) (hB : Short s B)
    (hE : Short s E) (hR : Short s R) (hg : Param.AxisAccess s g) (hq : Walk.Entries s q)
    (he : FastPowers s (fun x _ => e x)) (le : ∀ x l, l < R x → weight (n x) (e x l) ≤ D x) :
    ∃ (L : X → ℕ) (p a : X → Powers) (c : X → Coefs),
      Short s L ∧ FastPowers s p ∧ FastPowers s a ∧ Walk.Entries s c ∧
      (∀ x, Param.Degree 1 (n x+1) (D x) (B x + E x) (L x) (p x) (a x)) ∧
      ∀ x (T y : ℕ → ℝ) (t : ℝ), T 0 = t →
        (∀ i : Fin (n x), y i.val ^ (D x+1) =
          ∑ b ∈ range (D x+1), ∑ j ∈ range (B x+1),
            (g x i b j : ℝ) * t ^ j * y i.val ^ b) →
        (y (n x) ^ (D x+1) =
          ∑ l ∈ range (R x), ∑ j ∈ range (E x+1),
            (q x l j : ℝ) * t ^ j * Polar.mon (n x) y (e x l)) →
        Param.Solves 1 (n x+1) (D x) (L x) (p x) (a x) (c x) T y := by
  have k := Short.ofUnary hn
  exact ⟨fun x => length (D x) (B x) (E x) (R x),
    fun x => parameter (n x) (B x) (E x),
    fun x => spatial (n x) (D x) (B x) (E x) (R x) (e x),
    fun x => coefficients (D x) (B x) (E x) (R x) (g x) (q x),
    length_space hD hB hE hR,parameter_space k hB hE,spatial_space k hD hB hE hR he,
    coefficients_space k hD hB hE hR hg hq,fun x => degree _ _ (le x),
    fun _ _ _ _ => solves⟩

#print axioms merge
end Bridge.Workspace.ScaleMerge
