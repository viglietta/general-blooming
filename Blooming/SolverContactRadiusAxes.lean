import SolverAxisSample
import SolverSpecializeAxes

namespace FiniteDrawing.FiniteZero.ContactRadius.Axes
open Complexity Bridge.Workspace LeanCanny.ETR Set Thom
open SectionTerms (locus onVector applyAt placed)
open BoxSyntax (square square_eval)
open Bridge.Emit (ones)
noncomputable section

def transpose (g : Polar.Table) (u b : ℕ) := g b u
def chosen (M N : ℕ) (g : Polar.Table) :=
  Sweep.Pick.row (M+1) N (transpose g)
def axis (M N : ℕ) (g : Polar.Table) :=
  fromCoeffs N (transpose g (chosen M N g))

variable {M N : ℕ} {g : Polar.Table} {v : ℝ}

theorem axis_bounds (nz : Param.BivarNZ M N g) :
    chosen M N g ≤ M ∧ axis M N g ≠ 0 ∧ natDegree (axis M N g) ≤ N := by
  obtain ⟨b,hb,u,hu,n⟩ := nz
  have ok := Sweep.Pick.row_ok (r:=M+1) (d:=N) (p:=transpose g)
    ⟨u,Nat.lt_succ_of_le hu,b,hb,n⟩
  exact ⟨Nat.le_of_lt_succ ok.1,fromCoeffs_ne ok.2,fromCoeffs_degree _ _⟩

theorem transpose_eq (M N : ℕ) (g : Polar.Table) (v t : ℝ) :
    Param.Bivariate M N g t v =
      value M (fun u => value N (fun b => (transpose g u b : ℝ)) v) t := by
  unfold Param.Bivariate Extremum.twoValue value transpose
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

theorem axis_root (nz : Param.BivarNZ M N g) (zero : ∀ t, Param.Bivariate M N g t v = 0) :
    (axis M N g).eval v = 0 := by
  rw [axis,fromCoeffs_value]
  by_contra ne
  let c := fun u => value N (fun b => (transpose g u b : ℝ)) v
  have fin := (root_count (f:=c) (d:=M) ⟨chosen M N g,(axis_bounds nz).1,ne⟩).1
  exact Set.infinite_univ (α:=ℝ) (fin.subset (fun t _ => (transpose_eq M N g v t).symm.trans (zero t)))

def term (n : ℕ) (P : Term) := square (applyAt n 1 0 P)
def budget (n : ℕ) (P : Term) := (term n P).toData.size + 2
def cost (n : ℕ) (P : Term) (x : Fin n → ℝ) := onVector n P x ^ 2

theorem term_eq (n : ℕ) (P : Term) (p : Fin 1 → ℝ) (t : ℝ) (x : Fin n → ℝ) (y : ℝ) :
    (term n P).eval (Boundary.Syntax.env p t x y) = cost n P x := by
  rw [term,square_eval,placed (offset:=0) p t x y P x (by omega) (by intro i; simp),cost]

theorem degree (n : ℕ) (P : Term) : Degree (budget n P) (cost n P) := by
  let w := fun x : Fin n → ℝ => Boundary.Syntax.env (fun _ : Fin 1 => 0) 0 x 0
  have low (i : ℕ) : Degree 1 (fun x => w x i) := by
    unfold w Boundary.Syntax.env Formula.extend Boundary.Syntax.extend
    split_ifs <;> first | exact .coord _ | exact (Degree.const _).raise (by decide)
  have e := Boundary.Syntax.substitute (Boundary.Syntax.base_degree (term n P)) low
  simp only [w,term_eq] at e
  exact e.raise (Nat.le_add_right _ _)

variable {X : Type} {s : X → Word} {n : X → ℕ} {P : X → Term}

theorem equations (hn : Space s (fun x => ones (n x)))
    (hp : Space s (fun x => (P x).toData.toBits)) :
    ∃ D, Short s D ∧ ∃ A : ∀ x, Fin (n x) → Poly, Companion.Family s A ∧
      (∀ x i, A x i ≠ 0) ∧ (∀ x i, natDegree (A x i) ≤ D x) ∧
      ∀ x, ∀ z ∈ locus (n x) (P x), ∃ y ∈ pathComponentIn (locus (n x) (P x)) z,
        ∀ i, (A x i).eval (y i) = 0 := by
  have ht : Space s (fun x => (term (n x) (P x)).toData.toBits) :=
    BoxSyntax.square_space (SectionTerms.applyAt_space hn
      (Space.unaryConst s 1) (Space.unaryConst s 0) hp)
  have hd : Space s (fun x => ones (budget (n x) (P x))) := by
    apply (ht.unaryLength.unaryAdd (Space.unaryConst s 2)).change
    intro x
    rw [LeanCanny.Data.length_toBits]
    rfl
  obtain ⟨hM,hN,g,hg,nz,e⟩ := Param.axes hn hd ht
    (F:=fun x _ => cost (n x) (P x)) (by intro x; unfold budget; omega)
    (fun x => term_eq _ _)
  let M := fun x => Param.paramBound (n x) (budget (n x) (P x))
  let N := fun x => Param.coordBound (n x) (budget (n x) (P x))
  refine ⟨N,hN,fun x i => axis (M x) (N x) (g x i),?_,
    fun x i => (axis_bounds (nz x i)).2.1,fun x i => (axis_bounds (nz x i)).2.2,?_⟩
  · apply Companion.Family.ofFin (Short.ofUnary hn)
    intro Y u x i ctx hi
    have table : Walk.Entries u (fun y => g (x y) (i y)) := hg x i ctx hi
    have swap : Walk.Entries u (fun y => transpose (g (x y) (i y))) := by
      intro Z v y a b link ha hb
      exact table y link hb ha
    exact PolyAccess.ofCoeffs (hN.lift x ctx)
      (Sweep.Pick.ordinary (p:=fun y => transpose (g (x y) (i y))) swap
        (hM.lift x ctx).succ (hN.lift x ctx))
  · intro x z hz
    have zero : cost (n x) (P x) z = 0 :=
      sq_eq_zero_iff.mpr hz
    obtain ⟨y,hy,lim⟩ := perturb (degree (n x) (P x))
      (fun _ => sq_nonneg _) z zero
    have flip : {w | cost (n x) (P x) w = 0} = locus (n x) (P x) := by
      ext w
      exact sq_eq_zero_iff
    rw [flip] at hy
    exact ⟨y,hy,fun i => axis_root (nz x i) (fun t => e x t y lim i)⟩

#print axioms equations
end
end FiniteDrawing.FiniteZero.ContactRadius.Axes
