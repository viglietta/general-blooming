import SolverContactRadiusSample
import SolverTests

namespace FiniteDrawing.FiniteZero.ContactRadius.Form
open Complexity Bridge.Workspace LeanCanny.ETR Set
open SectionTerms (locus onVector)
open Layout (project)
open Boundary.Syntax (total total_eval total_space)
open Bridge.Emit (ones)
open Signs (tests Lifted surface)
noncomputable section

def dim (n : ℕ) (f : Formula) := n + (tests f).length
theorem inside (n : ℕ) (f : Formula) : n ≤ dim n f := Nat.le_add_right _ _
def term (n : ℕ) (f : Formula) (i : ℕ) :=
  Signs.residual (((tests f)[i]?).getD (.const 0)) (.var (n+i))
def poly (n : ℕ) (f : Formula) := total (term n f) (tests f).length

variable {n : ℕ} {f : Formula}

theorem poly_zero (n : ℕ) (f : Formula) (z : ℕ → ℝ) :
    (poly n f).eval z = 0 ↔ (Signs.equation n (tests f)).eval z = 0 := by
  have pos (i : ℕ) : 0 ≤ (term n f i).eval z := Signs.residual_nonneg _ _ _
  rw [poly,total_eval,Finset.sum_eq_zero_iff_of_nonneg (fun i _ => pos i),Signs.equation_ok]
  simp only [Finset.mem_range,term,Signs.residual_ok,Term.eval]
  constructor
  · intro h i
    simpa using h i.val i.isLt
  · intro h i hi
    simpa [hi] using h ⟨i,hi⟩

def flat (n : ℕ) (f : Formula) (w : Lifted n f) (i : Fin (dim n f)) := Signs.env n f w i.val
def pair (n : ℕ) (f : Formula) (z : Fin (dim n f) → ℝ) : Lifted n f :=
  (project (inside n f) z,fun i => z ⟨n+i.val,by unfold dim; omega⟩)

theorem flat_cont (n : ℕ) (f : Formula) : Continuous (flat n f) :=
  continuous_pi fun i => Signs.env_cont n f i.val

theorem pair_cont (n : ℕ) (f : Formula) : Continuous (pair n f) :=
  (Layout.project_cont _).prodMk (continuous_pi fun _ => continuous_apply _)

theorem env_pair (z : Fin (dim n f) → ℝ) :
    Signs.env n f (pair n f z) = Formula.extend z := by
  funext i
  by_cases h : i < n
  · have hi := h.trans_le (inside n f)
    simp [Signs.env,h,pair,project,Formula.extend,hi]
  · have ge : n ≤ i := by omega
    by_cases e : i < dim n f
    · have j : i-n < (tests f).length := by unfold dim at e; omega
      simp [Signs.env,h,pair,Formula.extend,j,e,Nat.add_sub_of_le ge]
    · have j : ¬i-n < (tests f).length := by unfold dim at e; omega
      simp [Signs.env,h,Formula.extend,j,e]

theorem flat_pair (z : Fin (dim n f) → ℝ) : flat n f (pair n f z) = z := by
  ext i
  rw [flat,env_pair]
  simp [Formula.extend]

theorem pair_flat (w : Lifted n f) : pair n f (flat n f w) = w := by
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
  · simp [pair,project,flat,Signs.env]
  · exact Signs.env_right n f w i

theorem pair_mem (z : Fin (dim n f) → ℝ) :
    z ∈ locus (dim n f) (poly n f) ↔ pair n f z ∈ surface n f := by
  change (poly n f).eval (Formula.extend z) = 0 ↔
    (Signs.equation n (tests f)).eval (Signs.env n f (pair n f z)) = 0
  rw [env_pair,poly_zero]

theorem flat_mem {w : Lifted n f} (hw : w ∈ surface n f) :
    flat n f w ∈ locus (dim n f) (poly n f) := by
  rwa [pair_mem,pair_flat]

theorem shadow_eq (arity : f.arity ≤ n) {z : Fin (dim n f) → ℝ}
    (hz : z ∈ locus (dim n f) (poly n f)) :
    project (inside n f) '' part (dim n f) (poly n f) z =
      Signs.shadow n f (project (inside n f) z) := by
  have eq : Signs.lift n f (project (inside n f) z) = pair n f z :=
    Signs.unique arity ((pair_mem z).mp hz)
  rw [Signs.shadow,eq]
  ext x
  constructor
  · rintro ⟨y,h,rfl⟩
    refine ⟨pair n f y,?_,rfl⟩
    have j : JoinedIn (locus (dim n f) (poly n f)) z y := h
    apply (j.map (pair_cont n f).continuousOn).mono
    rintro _ ⟨w,hw,rfl⟩
    exact (pair_mem _).mp hw
  · rintro ⟨w,h,rfl⟩
    refine ⟨flat n f w,?_,congrArg Prod.fst (pair_flat w)⟩
    have j : JoinedIn (surface n f) (pair n f z) w := h
    have p := j.map (flat_cont n f).continuousOn
    rw [flat_pair] at p
    apply p.mono
    rintro _ ⟨v,hv,rfl⟩
    exact flat_mem hv

variable {X : Type} {s : X → Word} {n : X → ℕ} {f : X → Formula}

theorem dim_space (hn : Space s (fun x => ones (n x)))
    (hf : Space s (fun x => (f x).toData.toBits)) :
    Space s (fun x => ones (dim (n x) (f x))) :=
  hn.unaryAdd hf.testUnaryLength

theorem poly_space (hn : Space s (fun x => ones (n x)))
    (hf : Space s (fun x => (f x).toData.toBits)) :
    Space s (fun x => (poly (n x) (f x)).toData.toBits) := by
  apply total_space (f:=fun x => term (n x) (f x)) hf.testUnaryLength
  intro Y u x i ctx hi
  exact ((hf.lift x ctx).testAt (Short.ofUnary hi)).residual
    ((hn.lift x ctx).unaryAdd hi).variableTerm

#print axioms shadow_eq
#print axioms poly_space
end
end FiniteDrawing.FiniteZero.ContactRadius.Form
