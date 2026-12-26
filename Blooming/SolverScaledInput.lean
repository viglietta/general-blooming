import SolverAxisSample
import SolverScaledTestSpace
import SolverParamGridSpace

namespace Bridge.Workspace.ScaledInput
open Complexity LeanCanny.ETR Finset Rewrite
open FiniteDrawing.FiniteZero.Thom
open FiniteDrawing.FiniteZero.Boundary.Syntax (env)
open Emit (ones)
open Param.Interp (param spatial sample mult)
noncomputable section

def table (n D : ℕ) (w : Coefs) (f : Term) (l j : ℕ) : ℤ :=
  if j = param 2 n D 0 l 0 then Grid.extract (2+n) D w (sample 2 n D (fun _ => f)) 0 l
  else 0

def coeff (n D : ℕ) (w : Coefs) (f : Term) (l : ℕ) : Poly :=
  fromCoeffs D (table n D w f l)

theorem coeff_eval (n D : ℕ) (w : Coefs) (f : Term) (l : ℕ) (t : ℝ) :
    (coeff n D w f l).eval t =
      (Grid.extract (2+n) D w (sample 2 n D (fun _ => f)) 0 l : ℝ) *
        t ^ param 2 n D 0 l 0 := by
  have lt : param 2 n D 0 l 0 < D+1 :=
    Grid.mono_lt _ D _ (Grid.exponent_weight (2+n) D l) 0 (by omega)
  rw [coeff,fromCoeffs_value,FiniteDrawing.FiniteZero.Thom.value,
    sum_eq_single_of_mem _ (mem_range.mpr lt)]
  · simp [table]
  · intro j _ ne
    simp [table,ne]

theorem param_eval {n : ℕ} (t : ℝ) (z : Fin n → ℝ) (e : ℕ → ℕ) :
    Polar.mon 2 (env (fun _ : Fin 1 => t) 1 z 0) e = t ^ e 0 := by
  simp [Polar.mon,prod_range_succ,env]

theorem recover {n D : ℕ} {w : Coefs} (hw : Grid.Moments D w) (P h : Term)
    (deg : (Param.sliceTerm n P h).toData.size ≤ D)
    (t : ℝ) (z : Fin n → ℝ) :
    (mult 2 n D w : ℝ) * Param.sliceCost n P h t z =
      ∑ l ∈ range ((D+1)^(2+n)), (coeff n D w (Param.sliceTerm n P h) l).eval t *
        Polar.mon n (Formula.extend z) (spatial 2 n D 0 l) := by
  have d := (SectionTerms.degree (2+n) (Param.sliceTerm n P h)).raise deg
  have a := Param.Interp.recover (k:=1+1) (n:=n) hw (fun _ => Param.sliceTerm n P h) 0 d
    (env (fun _ : Fin 1 => t) 1 z 0) (Formula.extend z)
  rw [Param.env_trunc,Param.slice_eval] at a
  rw [a]
  refine sum_congr rfl fun l _ => ?_
  rw [coeff_eval,param_eval,mul_assoc]

variable {X : Type} {s : X → Word} {n D : X → ℕ} {f P h : X → Term} {w : X → Coefs}

theorem coeff_space (hn : Space s (fun x => ones (n x))) (hd : Short s D)
    (hw : Walk.Entries s w) (hf : Space s (fun x => (f x).toData.toBits)) :
    PolyFamily s (fun x => coeff (n x) (D x) (w x) (f x)) := by
  have two := Space.unaryConst s 2
  have read : Param.ReadRHS s (fun x _ => f x) := by
    intro Y u x i ctx _
    exact hf.lift x ctx
  apply ScaleAxes.input (v:=fun x => table (n x) (D x) (w x) (f x)) hd
  intro Y u x l j ctx hl hj
  have k := Short.const u 0
  have power := Param.Interp.param_space two hn hd x ctx k hl k
  have c := Grid.extract_space (two.unaryAdd hn) hd hw
    (f:=fun x => sample 2 (n x) (D x) (fun _ => f x))
    (Param.Interp.sample_space two hn hd (rhs:=fun x _ => f x) read) x ctx k hl
  apply (ExactInt.cond (hj.eq_bit power) c (ExactInt.const u 0)).change
  intro y
  simp [table]

theorem input (hn : Space s (fun x => ones (n x)))
    (hp : Space s (fun x => (P x).toData.toBits)) (hh : Space s (fun x => (h x).toData.toBits)) :
    ∃ (R M D : X → ℕ) (C : X → ℤ) (p : X → ℕ → Poly) (e : X → ℕ → ℕ → ℕ),
      Short s R ∧ Short s M ∧ Short s D ∧ ExactInt s C ∧ (∀ x, 0 < C x) ∧
      PolyFamily s p ∧ FastPowers s (fun x _ => e x) ∧
      (∀ x l, l < R x → weight (n x) (e x l) ≤ D x) ∧
      (∀ x l, natDegree (p x l) ≤ M x) ∧
      ∀ x t (z : Fin (n x) → ℝ), (C x : ℝ) * Param.sliceCost (n x) (P x) (h x) t z =
        ∑ l ∈ range (R x), (p x l).eval t * Polar.mon (n x) (Formula.extend z) (e x l) := by
  let f (x : X) := Param.sliceTerm (n x) (P x) (h x)
  let d (x : X) := (f x).toData.size
  have hf : Space s (fun x => (f x).toData.toBits) := Param.slice_space hn hp hh
  have hd : Short s d := (Short.wordLength hf).change fun _ => LeanCanny.Data.length_toBits _
  have two := Space.unaryConst s 2
  obtain ⟨w,hw,mom⟩ := Grid.family hd
  refine ⟨fun x => (d x+1)^(2+n x),d,d,fun x => mult 2 (n x) (d x) (w x),
    fun x => coeff (n x) (d x) (w x) (f x),fun x => spatial 2 (n x) (d x) 0,
    hd.succ.radixPow (two.unaryAdd hn),hd,hd,Param.Interp.mult_space two hn hd hw,
    fun x => pow_pos (Grid.scale_pos (mom x)) _,coeff_space hn hd hw hf,
    ?_,fun x l _ => Param.Interp.spatial_le _ _ _ _ _,fun _ _ => fromCoeffs_degree _ _,
    fun x => recover (mom x) (P x) (h x) le_rfl⟩
  intro Y u x i v j ctx _ hv hj
  exact Param.Interp.spatial_space two hn hd x ctx (Short.const u 0) hv hj

#print axioms input

end
end Bridge.Workspace.ScaledInput
