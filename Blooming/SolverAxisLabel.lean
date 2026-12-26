import SolverCandidateRead
import SolverLevelPair
import SolverSpecializeLevel

namespace Bridge.Workspace.AxisLabel
open FiniteDrawing.FiniteZero Thom Complexity JetFamily
open scoped Classical
noncomputable section

def slots {p : Poly} {D d : ℕ} {f : ℕ → ℝ}
    (nz : p ≠ 0) (dp : natDegree p ≤ D) (live : ∃ b ≤ d, f b ≠ 0)
    (contains : ∀ y, value d f y = 0 → p.eval y = 0) :
    Candidates d f (SignHash.width D) where
  live i := occupied D p.coeff (Thom.modulus D p.coeff) i ∧ value d f (rootAt D p.coeff i) = 0
  point := rootAt D p.coeff
  nonzero := live
  valid _ h := h.2
  cover a ha := by
    have zero := contains a ha
    rw [eval_value dp] at zero
    have eq := rootAt_eq (coeff_ne nz dp) zero rfl
    exact ⟨_,root_label_lt D p.coeff a,⟨⟨a,zero,rfl⟩,by rw [eq]; exact ha⟩,eq⟩
  inj i j hi hj eq := by
    have l := (rootAt_spec hi.1).2
    rw [eq] at l
    exact l.symm.trans (rootAt_spec hj.1).2

variable {X : Type} {s : X → Word} {a : X → ℝ} {M N D i : X → ℕ}
    {g : X → Polar.Table} {p : X → Poly}

theorem active (A : LevelCode s a) (hM : Short s M) (hN : Short s N)
    (hg : Walk.Entries s g) (hp : PolyAccess s p) (hd : Short s D)
    (nz : ∀ x, p x ≠ 0) (dp : ∀ x, natDegree (p x) ≤ D x)
    (hi : Short s i) :
    Space s (fun x => [decide (occupied (D x) (p x).coeff (Thom.modulus (D x) (p x).coeff) (i x) ∧
      value (N x) (atLevel (M x) (g x) (a x)) (rootAt (D x) (p x).coeff (i x)) = 0)]) := by
  let V x := occupied (D x) (p x).coeff (Thom.modulus (D x) (p x).coeff) (i x)
  let f := @Subtype.val X V
  have ctx := (Space.id s).pull f
  let B := LevelCode.ofIndex (hp.lift f ctx) (hd.lift f ctx) (hi.lift f ctx)
    (fun y => nz (f y)) (fun y => dp (f y)) (fun y => y.property)
  have tab : Walk.Entries (fun y => s (f y)) (g ∘ f) := by
    intro Z w y j k sub hj hk
    exact hg (f ∘ y) (ctx.lift y sub) hj hk
  have result := (A.lift f ctx).mixed (g:=g ∘ f) B (hM.lift f ctx) (hN.lift f ctx) tab
  apply (Space.whenTrue (p:=V) (hp.root_occupied hd dp nz hi)
    (result.eq_bit (ExactInt.const _ 0))).change
  intro x
  by_cases valid : V x
  · rw [dite_eq_left valid]
    simp only [List.cons.injEq,and_true]
    rw [Bool.eq_iff_iff,decide_eq_true_eq,decide_eq_true_eq,Rational.signed_zero]
    exact (and_iff_right valid).symm
  · rw [dite_eq_right valid]
    unfold V at valid
    simp [valid]

theorem reader (A : LevelCode s a) (hM : Short s M) (hN : Short s N)
    (hg : Walk.Entries s g) (hp : PolyAccess s p) (hd : Short s D)
    (nz : ∀ x, p x ≠ 0) (dp : ∀ x, natDegree (p x) ≤ D x)
    (live : ∀ x, ∃ b ≤ N x, atLevel (M x) (g x) (a x) b ≠ 0)
    (covers : ∀ x y, Param.Bivariate (M x) (N x) (g x) (a x) y = 0 → (p x).eval y = 0) :
    Candidates.Reader s (fun x => slots (nz x) (dp x) (live x) (covers x)) := by
  refine ⟨hN,width_space hd,?_,?_⟩
  · intro Y u x i ctx hi
    have tab : Walk.Entries u (g ∘ x) := by
      intro Z w y j k sub hj hk
      exact hg (x ∘ y) (ctx.lift y sub) hj hk
    apply (active (g:=g ∘ x) (A.lift x ctx) (hM.lift x ctx) (hN.lift x ctx)
      tab (hp.lift x ctx) (hd.lift x ctx) (fun y => nz (x y)) (fun y => dp (x y)) hi).change
    intro y
    simp only [List.cons.injEq,and_true]
    rw [Bool.eq_iff_iff,decide_eq_true_eq,decide_eq_true_eq]
    rfl
  · intro Y u x i j ctx hi hj good
    let B := LevelCode.ofIndex (hp.lift x ctx) (hd.lift x ctx) hi
      (fun y => nz (x y)) (fun y => dp (x y)) (fun y => (good y).1)
    have tab : Walk.Entries u (g ∘ x) := by
      intro Z w y k l sub hk hl
      exact hg (x ∘ y) (ctx.lift y sub) hk hl
    apply ((A.lift x ctx).mixed (g:=fun y => table (g (x y)) (j y)) B
      (hM.lift x ctx) ((hN.lift x ctx).sub hj) (table_space (c:=g ∘ x) tab hj)).change
    intro y
    rw [JetFamily.eval]
    rfl

#print axioms reader
end
end Bridge.Workspace.AxisLabel
