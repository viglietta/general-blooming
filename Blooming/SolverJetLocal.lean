import SolverJetCombineUniform
import SolverScaleCut

namespace Bridge.Workspace.JetFamily
open Complexity FiniteDrawing.FiniteZero.Thom Filter Topology Finset
open Param (AxisAccess Consistent BivarNZ Bivariate)
open ScaleFamily (d)
open Emit (ones)
noncomputable section

variable {X : Type} {s : X → Word} {n M N r l : X → ℕ}
    {g : ∀ x, Fin (n x) → Polar.Table} {c : X → Polar.Table}

def localBound (M N : ℕ) := Scale.cap 1 M M (2*N)
def totalBound (n M N : ℕ) := bound n M N (localBound M N)

theorem localBound_space (hM : Short s M) (hN : Short s N) :
    Short s (fun x => localBound (M x) (N x)) := by
  have D := (Short.const s 2).mul hN
  have H := (Short.const s 1).mul hM
  have B := ScaleAxes.bound_space D hM H
  have E := ScaledTest.bound_space D hM H
  have K := (Short.const s 2).mul (D.succ.radixPow (Space.unaryConst s (1+1)))
  exact ((Short.const s (2*1)).mul (K.mul (B.add E))).add H

theorem scalar_test (M d : ℕ) (c : Polar.Table) (r : ℕ) (t : ℝ) (z : Fin 1 → ℝ) :
    ((1 : ℤ) : ℝ) * jet d (atLevel M c t) r (z 0) =
      ∑ j ∈ range (d-r+1), (ScaleFamily.coeff M (table c r) j).eval t *
        Polar.mon 1 (LeanCanny.ETR.Formula.extend z) (fun _ => j) := by
  rw [Int.cast_one,one_mul,← test]
  refine sum_congr rfl fun j _ => ?_
  simp [Polar.mon,LeanCanny.ETR.Formula.extend]

theorem gap_of_test {M d r l : ℕ} {c : Polar.Table} {a : ℝ}
    (h : Extremum.ValueGap (fun v w => ∃ z : Fin 1 → ℝ,
      (∀ i, Bivariate M (d-l) (table c l) v (z i) = 0) ∧
        jet d (atLevel M c v) r (z 0) = w) a) :
    Branch.Gap d (atLevel M c) a r l := by
  obtain ⟨ε,pos,near⟩ := h
  refine ⟨ε,pos,?_⟩
  filter_upwards [near] with t ht
  intro y root
  exact ht _ ⟨fun _ => y,fun _ => (eval M d c l t y).trans root,rfl⟩

theorem pair_cut (hM : Short s M) (hN : Short s N) (hc : Walk.Entries s c)
    (nz : ∀ x, BivarNZ (M x) (N x) (c x)) (hr : Short s r) (hl : Short s l)
    (le : ∀ x, l x ≤ d (M x) (N x) (c x)) :
    ∃ P : X → Poly, PolyAccess s P ∧
      ∀ x, P x ≠ 0 ∧ natDegree (P x) ≤ localBound (M x) (N x) ∧
        ∀ t, (P x).eval t ≠ 0 → Branch.Gap (d (M x) (N x) (c x))
          (atLevel (M x) (c x)) t (r x) (l x) := by
  let D x := d (M x) (N x) (c x)
  let G (x : X) (_ : Fin 1) := table (c x) (l x)
  let T (x : X) (t : ℝ) (z : Fin 1 → ℝ) := jet (D x) (atLevel (M x) (c x) t) (r x) (z 0)
  have hD : Short s D := ScaleFamily.d_space hM hN hc
  have input : AxisAccess s G := by
    intro Y u x i ctx hi Z v y a b sub ha hb
    exact table_space (c:=c) hc hl (x ∘ y) (ctx.lift y sub) ha hb
  have order (x : X) : D x ≤ N x := ScaleFamily.d_le _ _ _
  have powers : Rewrite.FastPowers s (fun _ _ j _ => j) := by
    intro Y u x i j b ctx hi hj hb
    exact hj
  have wt (x : X) (j : ℕ) (little : j < D x-r x+1) : Rewrite.weight 1 (fun _ => j) ≤ 2*N x := by
    simp only [Rewrite.weight,sum_range_one]
    have := order x
    omega
  obtain ⟨_,P,hP,ok⟩ := Scale.test_cut (n:=fun _ => 1) (G:=G)
    (p:=fun x => ScaleFamily.coeff (M x) (table (c x) (r x))) (e:=fun _ j _ => j)
    (C:=fun _ => 1) (test:=T) (Space.unaryConst s 1) hM (hD.sub hl) (hD.sub hr).succ hM
    ((Short.const s 2).mul hN) input (fun x _ => nonzero (nz x) (le x))
    (coeff_space hM hc hr) powers (fun x => by have := order x; omega)
    (fun x => ⟨N x,rfl⟩) wt (fun _ _ _ => fromCoeffs_degree _ _) (fun _ => by decide)
    (fun x => scalar_test (M x) (D x) (c x) (r x))
  exact ⟨P,hP,fun x => ⟨(ok x).1,(ok x).2.1,fun t away =>
    gap_of_test ((ok x).2.2 t away)⟩⟩

theorem local_cuts (hM : Short s M) (hN : Short s N)
    (hg : AxisAccess s g) (nz : ∀ x i, BivarNZ (M x) (N x) (g x i)) :
    LocalCuts s M N (fun x => localBound (M x) (N x)) g := by
  intro Y u x i r l ctx hi hr hl _ le
  exact pair_cut (c:=fun y => g (x y) (i y)) (hM.lift x ctx) (hN.lift x ctx)
    (hg x i ctx hi) (fun y => nz _ _) hr hl le

theorem cuts (hn : Space s (fun x => ones (n x))) (hM : Short s M) (hN : Short s N)
    (hg : AxisAccess s g) (nz : ∀ x i, BivarNZ (M x) (N x) (g x i)) :
    let D := fun x => totalBound (n x) (M x) (N x)
    Short s D ∧ ∃ C : X → Poly, PolyAccess s C ∧ ∀ x, C x ≠ 0 ∧ natDegree (C x) ≤ D x ∧
      ∀ I : Set ℝ, IsOpen I → (∀ t ∈ I, (C x).eval t ≠ 0) →
        Consistent (M x) (fun i => d (M x) (N x) (g x i)) (g x) I :=
  aggregate hn hM hN (localBound_space hM hN) hg nz (local_cuts hM hN hg nz)

#print axioms pair_cut
#print axioms cuts
end
end Bridge.Workspace.JetFamily
