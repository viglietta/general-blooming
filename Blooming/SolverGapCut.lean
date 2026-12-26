import SolverScaleFamilySpace
import SolverValueGap
import SolverIndexFactor

namespace Bridge.Workspace.GapCut
open Complexity FiniteDrawing.FiniteZero.Thom
open Param (BivarNZ Bivariate)
open Extremum (ValueGap)
noncomputable section

def reversed (N : ℕ) (q : Polar.Table) : Polar.Table := fun b => q (N-b)
def index (M N : ℕ) (q : Polar.Table) := N - ScaleFamily.d M N (reversed N q)
def cut (M N : ℕ) (q : Polar.Table) (A : Poly) :=
  ScaleFamily.lead M N (reversed N q) * A

variable {M N D E : ℕ} {q : Polar.Table} {A : Poly} {C : ℤ} {a : ℝ}

theorem reverse_live (nz : BivarNZ M N q) : BivarNZ M N (reversed N q) := by
  obtain ⟨b,hb,u,hu,ne⟩ := nz
  refine ⟨N-b,Nat.sub_le _ _,u,hu,?_⟩
  rwa [reversed,Nat.sub_sub_self hb]

theorem below (b : ℕ) (hb : b < index M N q) (i : ℕ) (hi : i ≤ M) : q b i = 0 := by
  unfold index at hb
  have le : b ≤ N := by omega
  by_contra ne
  have d := ScaleFamily.d_max (g:=reversed N q) (Nat.sub_le N b) hi
    (by rwa [reversed,Nat.sub_sub_self le])
  omega

theorem nonzero (nz : BivarNZ M N q) (ne : A ≠ 0) : cut M N q A ≠ 0 :=
  product_ne (ScaleFamily.lead_ne (reverse_live nz)) ne

theorem degree (M N : ℕ) (q : Polar.Table) (da : natDegree A ≤ E) :
    natDegree (cut M N q A) ≤ M + E :=
  (degree_mul_le _ _).trans (Nat.add_le_add (fromCoeffs_degree M _) da)

theorem gap {Z : Type} {root : ℝ → Z → Prop} {test : ℝ → Z → ℝ}
    (pos : 0 < C)
    (law : ∀ t z, root t z → ∃ y, Bivariate M N q t y = 0 ∧
      y^(D+1) = (C : ℝ) * A.eval t ^ (D+1) * test t z)
    (good : (cut M N q A).eval a ≠ 0) :
    ValueGap (fun t v => ∃ z, root t z ∧ test t z = v) a := by
  rw [cut,Polynomial.eval_mul,mul_ne_zero_iff] at good
  let g := fun j i => (q j i : ℝ)
  have lo : ∀ b < index M N q, ∀ i ≤ M, g b i = 0 :=
    fun b hb i hi => by rw [show g b i = (q b i : ℝ) by rfl,below b hb i hi,Int.cast_zero]
  have live : value M (g (index M N q)) a ≠ 0 := by
    have v := good.1
    rw [ScaleFamily.lead,ScaleFamily.coeff,fromCoeffs_value] at v
    exact v
  have sep := Extremum.scaled_gap (show index M N q ≤ N from Nat.sub_le _ _) lo live
    (eval_cont A).continuousAt good.2 (D+1)
  have cn : (C : ℝ) ≠ 0 := Int.cast_ne_zero.mpr pos.ne'
  apply sep.scaled (A:=fun _ => (C : ℝ)) (p:=1) continuousAt_const cn
  apply Filter.Eventually.of_forall
  rintro t _ ⟨z,hz,rfl⟩
  obtain ⟨y,zero,eq⟩ := law t z hz
  refine ⟨(C : ℝ) * test t z,⟨y,zero,?_⟩,by simp⟩
  rw [eq]
  ring

variable {X : Type} {s : X → Word} {m n : X → ℕ} {p : X → Polar.Table} {B : X → Poly}

theorem access (hm : Short s m) (hn : Short s n) (hp : Walk.Entries s p)
    (hb : PolyAccess s B) : PolyAccess s (fun x => cut (m x) (n x) (p x) (B x)) := by
  have rev : Walk.Entries s (fun x => reversed (n x) (p x)) := by
    intro Y u x b i ctx hrow hi
    exact hp x ctx ((hn.lift x ctx).sub hrow) hi
  exact (ScaleFamily.lead_space (g:=fun x => reversed (n x) (p x)) hm hn rev).mul hb

theorem effective {Z : X → Type} {root : ∀ x, ℝ → Z x → Prop}
    {test : ∀ x, ℝ → Z x → ℝ} {M N E D : X → ℕ} {A : X → Poly}
    {q : X → Polar.Table} {C : X → ℤ}
    (hm : Short s M) (hn : Short s N) (hq : Walk.Entries s q)
    (nz : ∀ x, BivarNZ (M x) (N x) (q x))
    (ha : PolyAccess s A) (ne : ∀ x, A x ≠ 0) (da : ∀ x, natDegree (A x) ≤ E x)
    (pos : ∀ x, 0 < C x)
    (law : ∀ x t z, root x t z → ∃ y, Bivariate (M x) (N x) (q x) t y = 0 ∧
      y^(D x+1) = (C x : ℝ) * (A x).eval t ^ (D x+1) * test x t z) :
    ∃ qcut : X → Poly, PolyAccess s qcut ∧
      ∀ x, qcut x ≠ 0 ∧ natDegree (qcut x) ≤ M x + E x ∧
        ∀ t, (qcut x).eval t ≠ 0 →
          ValueGap (fun t v => ∃ z, root x t z ∧ test x t z = v) t :=
  ⟨_,access hm hn hq ha,fun x => ⟨nonzero (nz x) (ne x),degree _ _ _ (da x),
    fun _ => gap (root:=root x) (test:=test x) (pos x) (law x)⟩⟩

#print axioms effective

end
end Bridge.Workspace.GapCut
