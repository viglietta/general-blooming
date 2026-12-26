import SolverJetLocal
import SolverSectionLimit

namespace Bridge.Workspace.Specialize
open Complexity FiniteDrawing.FiniteZero FiniteDrawing.FiniteZero.Thom Filter Topology Finset
open Param (BivarNZ Bivariate AxisAccess)
open JetFamily (atLevel)
noncomputable section

theorem impossible {M N : ℕ} {g : Polar.Table} {t y : ℝ}
    (nz : ∃ b ≤ N, atLevel M g t b ≠ 0) (zero : Bivariate M N g t y = 0)
    (gap : Extremum.ValueGap (fun v w => Bivariate M N g t v = w) y) : False := by
  obtain ⟨r,pos,near⟩ := gap
  have small : ∀ᶠ v in 𝓝 y, |Bivariate M N g t v| < r :=
    (value_cont N (atLevel M g t)).abs.continuousAt.eventually (gt_mem_nhds (by
      change |Bivariate M N g t y| < r
      rw [zero,abs_zero]
      exact pos))
  have all : ∀ᶠ v in 𝓝 y, Bivariate M N g t v = 0 := by
    filter_upwards [near,small] with v hv lt
    exact by_contra fun ne => lt.not_ge (hv _ rfl ne)
  obtain ⟨a,b,mem,sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp all
  exact Set.Ioo_infinite (lt_trans mem.1 mem.2) ((root_count nz).1.subset sub)

theorem scalar (M N : ℕ) (g : Polar.Table) (v : ℝ) (z : Fin 1 → ℝ) :
    ((1 : ℤ) : ℝ) * Bivariate M N g (z 0) v =
      ∑ j ∈ range (M+1), (fromCoeffs N (fun i => g i j)).eval v *
        Polar.mon 1 (LeanCanny.ETR.Formula.extend z) (fun _ => j) := by
  rw [Int.cast_one,one_mul,Bivariate,Sweep.transpose_value]
  unfold value
  refine sum_congr rfl fun j _ => ?_
  rw [fromCoeffs_value]
  simp [Polar.mon,LeanCanny.ETR.Formula.extend,value]

def bound (D M N : ℕ) := Scale.cap 1 0 N (2*(D+M))

set_option maxHeartbeats 400000 in
theorem effective {X : Type} {s : X → Word} {D M N : X → ℕ}
    {r : X → Poly} {g : X → Polar.Table}
    (hD : Short s D) (hM : Short s M) (hN : Short s N)
    (hr : PolyAccess s r) (nz : ∀ x, r x ≠ 0) (dp : ∀ x, natDegree (r x) ≤ D x)
    (hg : Walk.Entries s g) :
    Short s (fun x => bound (D x) (M x) (N x)) ∧
    ∃ p : X → Poly, PolyAccess s p ∧ ∀ x, p x ≠ 0 ∧
      natDegree (p x) ≤ bound (D x) (M x) (N x) ∧
      ∀ t y, (r x).eval t = 0 → (∃ b ≤ N x, atLevel (M x) (g x) t b ≠ 0) →
        Bivariate (M x) (N x) (g x) t y = 0 → (p x).eval y = 0 := by
  obtain ⟨a,ha,eq⟩ := hr
  let G (x : X) (_ : Fin 1) : Polar.Table := fun b _ => a x b
  have access : AxisAccess s G := by
    intro Y u x i ctx hi Z v y b j sub hb hj
    exact ha (x ∘ y) (ctx.lift y sub) hb
  have good (x : X) (i : Fin 1) : BivarNZ 0 (D x) (G x i) := by
    refine ⟨natDegree (r x),dp x,0,le_rfl,?_⟩
    intro bad
    exact lc_ne (nz x) (by rw [lc,← eq,show a x _ = 0 from bad,Int.cast_zero])
  have trans : Walk.Entries s (fun x j i => g x i j) := by
    intro Y u x j i ctx hj hi
    exact hg x ctx hi hj
  have powers : Rewrite.FastPowers s (fun _ _ j _ => j) := by
    intro Y u x i j b ctx hi hj hb
    exact hj
  have wt (x : X) (j : ℕ) (hj : j < M x+1) : Rewrite.weight 1 (fun _ => j) ≤ 2*(D x+M x) := by
    simp only [Rewrite.weight,sum_range_one]
    omega
  obtain ⟨short,p,hp,ok⟩ := Scale.test_cut (n:=fun _ => 1) (G:=G)
    (p:=fun x j => fromCoeffs (N x) (fun i => g x i j)) (e:=fun _ j _ => j)
    (C:=fun _ => 1) (test:=fun x v z => Bivariate (M x) (N x) (g x) (z 0) v)
    (Space.unaryConst s 1) (Short.const s 0) hD hM.succ hN
    ((Short.const s 2).mul (hD.add hM)) access good (ScaleAxes.input (v:=fun x j i => g x i j) hN trans) powers
    (fun x => by omega) (fun x => ⟨D x + M x,rfl⟩) wt (fun _ _ _ => fromCoeffs_degree _ _)
    (fun _ => by decide) (fun x => scalar (M x) (N x) (g x))
  refine ⟨short,p,hp,fun x => ⟨(ok x).1,(ok x).2.1,?_⟩⟩
  intro t y rt live zero
  by_contra away
  apply impossible live zero
  apply ((ok x).2.2 y away).mono
  filter_upwards with v
  intro w h
  refine ⟨fun _ => t,fun i => ?_,h⟩
  rw [eval_value (dp x)] at rt
  simp only [G,Bivariate,Extremum.twoValue,value,zero_add,sum_range_one,pow_zero,mul_one,eq]
  exact rt

#print axioms effective
end
end Bridge.Workspace.Specialize
