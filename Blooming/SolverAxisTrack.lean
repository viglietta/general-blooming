import SolverAxisCover
import SolverSectionLimit
import SolverBranchRead
import SolverValueGap

namespace Bridge.Workspace.Param
open FiniteDrawing.FiniteZero Thom Sweep Set
open SectionTerms (locus onVector)
noncomputable section

variable {n M : ℕ} {d : Fin n → ℕ} {g : Fin n → Polar.Table} {I : Set ℝ} {a b : ℝ}

def coefficients (M : ℕ) (g : Fin n → Polar.Table) (i : Fin n) (t : ℝ) (j : ℕ) :=
  value M (fun u => (g i j u : ℝ)) t

def Fits (M : ℕ) (d : Fin n → ℕ) (g : Fin n → Polar.Table) (v : ℝ) (z : Fin n → ℝ) :=
  ∀ i, Bivariate M (d i) (g i) v (z i) = 0

def Consistent (M : ℕ) (d : Fin n → ℕ) (g : Fin n → Polar.Table) (I : Set ℝ) :=
  ∀ i, Branch.Stable (d i) (coefficients M g i) I

abbrev Tags (d : Fin n → ℕ) := ∀ i, Fin (SignHash.width (d i))

def route (M : ℕ) (g : Fin n → Polar.Table) (d : Fin n → ℕ) (u : Tags d) (t : ℝ) (i : Fin n) :=
  rootAt (d i) (coefficients M g i t) (u i).val

def identify (M : ℕ) (g : Fin n → Polar.Table) (d : Fin n → ℕ) (v : ℝ) (z : Fin n → ℝ) :
    Tags d := fun i => ⟨_,root_label_lt (d i) (coefficients M g i v) (z i)⟩

theorem route_cont (ok : Consistent M d g I) (conn : IsPreconnected I) (u : Tags d) :
    ContinuousOn (route M g d u) I :=
  continuousOn_pi.mpr fun i => (ok i).read_continuous conn _

theorem follow (ok : Consistent M d g I) (conn : IsPreconnected I)
    (ha : a ∈ I) {z : Fin n → ℝ} (fit : Fits M d g a z) :
    let γ := route M g d (identify M g d a z)
    γ a = z ∧ ∀ t ∈ I, Fits M d g t (γ t) := by
  intro γ
  constructor
  · exact funext fun i => rootAt_eq ⟨_,le_rfl,(ok i).lead a ha⟩ (fit i) rfl
  intro t ht i
  have h : γ t i = Branch.transport (d i) (coefficients M g i) a (z i) t :=
    (ok i).transport_read conn ha (fit i) ht
  rw [h]
  exact ((ok i).global_branch conn ha (fit i)).2.2 t ht |>.1

theorem algebraic {γ : ℝ → Fin n → ℝ} (nz : ∀ i, BivarNZ M (d i) (g i))
    (ok : ∀ t ∈ I, Fits M d g t (γ t)) : Algebraic I γ := by
  intro i
  obtain ⟨r,lr,u,lu,ne⟩ := nz i
  exact ⟨d i,M,fun j v => (g i j v : ℝ),⟨r,lr,u,lu,by simpa using ne⟩,fun t ht => ok t ht i⟩

#print axioms follow
#print axioms algebraic

end
end Bridge.Workspace.Param
