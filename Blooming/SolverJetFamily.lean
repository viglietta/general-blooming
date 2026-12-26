import SolverScaleFamilySpace
import SolverBranchLocal

namespace Bridge.Workspace.JetFamily
open Complexity FiniteDrawing.FiniteZero.Thom Finset
open Param (Bivariate BivarNZ)
noncomputable section

def table (c : Polar.Table) (r : ℕ) : Polar.Table :=
  fun b j => intDiff (fun i => c i j) r b

def atLevel (M : ℕ) (c : Polar.Table) (t : ℝ) (b : ℕ) :=
  value M (fun j => (c b j : ℝ)) t

theorem atLevel_cont (M : ℕ) (c : Polar.Table) (b : ℕ) :
    Continuous (fun t => atLevel M c t b) :=
  value_cont _ _

theorem atLevel_coeff (M : ℕ) (c : Polar.Table) (t : ℝ) (b : ℕ) :
    (ScaleFamily.coeff M c b).eval t = atLevel M c t b :=
  fromCoeffs_value _ _ _

theorem trim (M N : ℕ) (c : Polar.Table) (t y : ℝ) :
    value (ScaleFamily.d M N c) (atLevel M c t) y = Bivariate M N c t y := by
  simpa only [atLevel_coeff,value] using ScaleFamily.trim M N c t y

theorem row (M : ℕ) (c : Polar.Table) (r : ℕ) (t : ℝ) (b : ℕ) :
    atLevel M (table c r) t b = (diff^[r] (atLevel M c t)) b := by
  rw [iterate_diff]
  unfold atLevel value
  rw [sum_mul]
  apply sum_congr rfl
  intro j _
  simp only [table,intDiff_cast,iterate_diff]
  ring

theorem eval (M d : ℕ) (c : Polar.Table) (r : ℕ) (t y : ℝ) :
    Bivariate M (d-r) (table c r) t y = jet d (atLevel M c t) r y := by
  change value (d-r) (atLevel M (table c r) t) y = _
  rw [show atLevel M (table c r) t = diff^[r] (atLevel M c t) from funext (row M c r t)]
  rfl

theorem test (M d : ℕ) (c : Polar.Table) (r : ℕ) (t y : ℝ) :
    (∑ b ∈ range (d-r+1), (ScaleFamily.coeff M (table c r) b).eval t * y^b) =
      jet d (atLevel M c t) r y := by
  simp only [atLevel_coeff,row]
  rfl

variable {M N d r : ℕ} {c : Polar.Table}

theorem top_live (live : ∃ j ≤ M, c d j ≠ 0) (le : r ≤ d) :
    ∃ j ≤ M, table c r (d-r) j ≠ 0 := by
  obtain ⟨j,hj,nz⟩ := live
  refine ⟨j,hj,?_⟩
  rw [table,intDiff,Nat.sub_add_cancel le]
  exact mul_ne_zero nz (Finset.prod_ne_zero_iff.mpr fun i _ => by positivity)

theorem nonzero (nz : BivarNZ M N c) (le : r ≤ ScaleFamily.d M N c) :
    BivarNZ M (ScaleFamily.d M N c - r) (table c r) :=
  ⟨_,le_rfl,top_live (ScaleFamily.d_live nz) le⟩

theorem degree (nz : BivarNZ M N c) (le : r ≤ ScaleFamily.d M N c) :
    ScaleFamily.d M (ScaleFamily.d M N c - r) (table c r) = ScaleFamily.d M N c - r := by
  obtain ⟨j,hj,nz'⟩ := top_live (ScaleFamily.d_live nz) le
  exact le_antisymm (ScaleFamily.d_le _ _ _) (ScaleFamily.d_max le_rfl hj nz')

theorem leading (t : ℝ) (le : r ≤ d) :
    atLevel M (table c r) t (d-r) =
      atLevel M c t d * ∏ i ∈ range r, ((d-r+i+1 : ℕ) : ℝ) := by
  rw [row,iterate_diff,Nat.sub_add_cancel le]

theorem leading_ne {t : ℝ} (nz : atLevel M c t d ≠ 0) (le : r ≤ d) :
    atLevel M (table c r) t (d-r) ≠ 0 := by
  rw [leading t le]
  exact mul_ne_zero nz (Finset.prod_ne_zero_iff.mpr fun i _ => by positivity)

theorem stable {I : Set ℝ} (op : IsOpen I)
    (lead : ∀ a ∈ I, (ScaleFamily.lead M N c).eval a ≠ 0)
    (gap : ∀ a ∈ I, ∀ r ≤ ScaleFamily.d M N c, ∀ s ≤ ScaleFamily.d M N c,
      Branch.Gap (ScaleFamily.d M N c) (atLevel M c) a r s) :
    Branch.Stable (ScaleFamily.d M N c) (atLevel M c) I :=
  ⟨op,fun j _ => (atLevel_cont _ _ j).continuousOn,fun a ha =>
    (atLevel_coeff M c a _).symm.trans_ne (lead a ha),gap⟩

section Machine
variable {X : Type} {s : X → Word} {M N r : X → ℕ} {c : X → Polar.Table}

theorem weight (hc : Walk.Entries s c) :
    Polar.WeightAccess s (fun x => table (c x)) := by
  intro Y u x q b j ctx hq hb hj
  have col : IntFamily u (fun y i => c (x y) i (j y)) := by
    intro Z v y i hy hi
    exact hc (x ∘ y) (ctx.lift y hy) hi (hj.lift y hy)
  exact col.iteratedDerivative hq id (Space.id u) hb

theorem table_space (hc : Walk.Entries s c) (hr : Short s r) :
    Walk.Entries s (fun x => table (c x) (r x)) := by
  intro Y u x b j ctx hb hj
  exact weight (c:=c) hc x ctx (hr.lift x ctx) hb hj

theorem coeff_space (hM : Short s M) (hc : Walk.Entries s c) (hr : Short s r) :
    PolyFamily s (fun x => ScaleFamily.coeff (M x) (table (c x) (r x))) :=
  ScaleAxes.input (v:=fun x => table (c x) (r x)) hM (table_space hc hr)

theorem top_space (hM : Short s M) (hN : Short s N) (hc : Walk.Entries s c) (hr : Short s r) :
    PolyAccess s (fun x => ScaleFamily.coeff (M x) (table (c x) (r x))
      (ScaleFamily.d (M x) (N x) (c x) - r x)) :=
  coeff_space (c:=c) hM hc hr id (Space.id s) ((ScaleFamily.d_space hM hN hc).sub hr)

end Machine

#print axioms eval
#print axioms nonzero
#print axioms stable
#print axioms table_space
#print axioms coeff_space
#print axioms top_space
end
end Bridge.Workspace.JetFamily
