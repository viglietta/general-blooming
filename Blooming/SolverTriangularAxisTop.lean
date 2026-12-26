import SolverTriangularAxisLaw

namespace Bridge.Workspace.Triangular.LocalAxis
open LeanCanny.ETR FiniteDrawing.FiniteZero Finset Boundary
open Param (AxisLaw axisRow)
open scoped Classical
noncomputable section

variable {k n d M N : ℕ} {f : Term} {c : Polar.Table}

def indicator (M N : ℕ) (c : Polar.Table) (z : Fin k → ℝ) (j : ℕ) : ℤ :=
  if Live M N (rows M c j z) then 1 else 0

def top (M N : ℕ) (c : Polar.Table) (z : Fin k → ℝ) := lastNZ (indicator M N c z) M

def axis (M N : ℕ) (c : Polar.Table) (z : Fin k → ℝ) :=
  rows M c (top M N c z) z

theorem top_le (M N : ℕ) (c : Polar.Table) (z : Fin k → ℝ) : top M N c z ≤ M :=
  lastNZ_le _ _

theorem Live.witness {g : ℕ → ℕ → ℝ} (h : Live M N g) :
    ∃ v t, Extremum.twoValue N M g v t ≠ 0 := by
  obtain ⟨b,hb,yes⟩ := h
  obtain ⟨v,nonzero⟩ := BoxCut.live (c:=g b) yes
  exact ⟨v,BoxCut.live (c:=fun j => Thom.value M (g j) v) ⟨b,hb,nonzero⟩⟩

theorem live_axis (z : Fin k → ℝ)
    (safe : ∀ T, Polar.row (1+k+1) M c T N ≠ 0) :
    Live M N (axis M N c z) := by
  obtain ⟨i,hi,j,hj,⟨v,ne⟩,_⟩ := Symbolic.choose_lead (params z) 0 safe
  rw [row_value] at ne
  have yes : Live M N (rows M c i z) := by
    refine ⟨j,hj,?_⟩
    by_contra! zero
    apply ne
    exact sum_eq_zero fun u hu => by rw [zero _ (Nat.le_of_lt_succ (mem_range.mp hu)),zero_mul]
  have e : indicator M N c z (top M N c z) ≠ 0 :=
    lastNZ_exists _ _ ⟨i,hi,by simp [indicator,yes]⟩
  unfold axis
  by_contra no
  exact e (ite_eq_right no)

theorem higher (z : Fin k → ℝ) (t : ℝ) {j : ℕ} (hj : j ≤ M) (gt : top M N c z < j)
    (b : ℕ) (hb : b ≤ N) : Param.coeff M c (params z t) j b = 0 := by
  have zero : indicator M N c z j = 0 := lastNZ_high _ _ _ gt hj
  rw [row_value,Thom.value]
  apply sum_eq_zero
  intro u hu
  have ev : rows M c j z b u = 0 := by
    by_contra no
    have alive : Live M N (rows M c j z) :=
      ⟨b,hb,u,Nat.le_of_lt_succ (mem_range.mp hu),no⟩
    simp [indicator,alive] at zero
  rw [ev,zero_mul]

theorem through {F : (Fin (1+k) → ℝ) → (Fin n → ℝ) → ℝ} {i : Fin n}
    (ok : ∀ p t x y, f.eval (Syntax.env p t x y) = F p x)
    (law : AxisLaw (1+k) n d M N f i c) (z : Fin k → ℝ) (v : ℝ)
    (x : Fin n → ℝ) (lim : ((0:ℝ),x) ∈ closure (stationary d (F (params z v)))) :
    Extremum.twoValue N M (axis M N c z) v (x i) = 0 := by
  have above : ∀ j ≤ M, top M N c z < j → ∀ b ≤ N,
      Param.coeff M c (params z v) j b = 0 := fun j hj h => higher z v hj h
  have h := vanishes ok law (top_le M N c z) _ x above lim
  simpa only [Extremum.twoValue,axis,axisRow,Thom.value,row_value] using h

#print axioms through
#print axioms live_axis
end
end Bridge.Workspace.Triangular.LocalAxis
