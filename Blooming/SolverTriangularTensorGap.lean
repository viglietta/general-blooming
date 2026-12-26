import SolverTriangularTensorFrame
import SolverTriangularTensorValue
import SolverTriangularRows

namespace Bridge.Workspace.Triangular.Tensor.Frame
open Filter Topology Extremum Finset
open FiniteDrawing.FiniteZero
open Menu (append)
noncomputable section

variable {k n m E B R : ℕ} (f : Frame k n m E B R)

def leadMenu : Menu k :=
  Menu.fromRows (R:=n) (D:=B)
    (F:=fun j v => f.P v j (f.d j)) (T:=fun j H u => f.S H u j (f.d j))
    (fun j hj => f.left j hj (f.d j)) (fun j _ H u => f.gridP H u j (f.d j))

def coeffMenu : Menu k :=
  Menu.fromRows (R:=2^(m*n)+1) (F:=f.coeff) (T:=f.grid)
    (fun _ h => f.coeff_degree (Nat.le_of_lt_succ h)) (fun l _ => f.coeff_grid l)

def menu : Menu k := f.leadMenu.union f.coeffMenu

def Good (z : Fin k → ℝ) := ∀ j < n, ∃ t, f.P (append z t) j (f.d j) ≠ 0

def Roots (v : Fin (k+1) → ℝ) (x : ℕ → ℝ) :=
  ∀ j < n, Thom.value (f.d j) (f.P v j) (x j) = 0

theorem cont_append (z : Fin k → ℝ) : Continuous (append z) := by
  apply continuous_pi
  intro i
  by_cases h : i.val < k
  · simp only [append,dite_eq_left h]; exact continuous_const
  · simp only [append,dite_eq_right h]; exact continuous_id

variable {f} {z : Fin k → ℝ} {a : ℝ}

theorem lead_at (good : f.Good z) (clear : ¬ f.menu.Root z a) :
    ∀ j < n, f.P (append z a) j (f.d j) ≠ 0 :=
  fun j hj eq => clear (Menu.root_union.mpr (.inl (Menu.root_rows.mpr ⟨j,hj,good j hj,eq⟩)))

theorem gap (good : f.Good z) (clear : ¬ f.menu.Root z a) :
    ValueGap (fun t v => ∃ x, f.Roots (append z t) x ∧ test n R f.e (f.Q (append z t)) x = v) a := by
  let g l t := f.coeff l (append z t)
  have zero : g 0 a ≠ 0 := by simp only [g,coeff,char_zero,ne_eq,one_ne_zero,not_false_eq_true]
  have sep : ValueGap (fun t v => equation (2^(m*n)) g t v = 0) a := by
    apply equation_gap (fun _ hl => (f.coeff_degree hl).continuous.comp (cont_append z)) ⟨a,zero⟩
    intro j hj live eq
    exact clear (Menu.root_union.mpr (.inr
      (Menu.root_rows.mpr ⟨j,Nat.lt_succ_of_le hj,live,eq⟩)))
  have lead := lead_at good clear
  have c (j) (hj : j < n) : Continuous (fun t => f.P (append z t) j (f.d j)) :=
    (f.left j hj (f.d j)).continuous.comp (cont_append z)
  have ca : Continuous (fun t => scale n E f.d (f.P (append z t))) :=
    continuous_finsetProd _ fun j hj => (c j (mem_range.mp hj)).pow E
  have live : scale n E f.d (f.P (append z a)) ≠ 0 :=
    prod_ne_zero_iff.mpr fun j hj => pow_ne_zero _ (lead j (mem_range.mp hj))
  have base : Continuous (fun t => ∏ j ∈ range n, f.P (append z t) j (f.d j)) :=
    continuous_finsetProd _ fun j hj => c j (mem_range.mp hj)
  have nz : (∏ j ∈ range n, f.P (append z a) j (f.d j)) ≠ 0 :=
    prod_ne_zero_iff.mpr fun j hj => lead j (mem_range.mp hj)
  apply sep.scaled (A:=fun t => scale n E f.d (f.P (append z t))) (p:=1) ca.continuousAt live
  filter_upwards [base.continuousAt.eventually_ne nz] with t ht
  rintro _ ⟨x,roots,rfl⟩
  have pos (j) (hj : j < n) : 0 < f.d j := by
    by_contra! h
    have e := Nat.eq_zero_of_le_zero h
    have eq := roots j hj
    have ne := prod_ne_zero_iff.mp ht j (mem_range.mpr hj)
    rw [e] at ne
    apply ne
    simpa only [e,Thom.value,Nat.zero_add,sum_range_one,pow_zero,mul_one] using eq
  exact ⟨scale n E f.d (f.P (append z t)) * test n R f.e (f.Q (append z t)) x,
    law f.left f.right f.integral_left f.integral_right f.bound f.cap pos
    (append z t) x roots,by rw [pow_one,pow_one]⟩

#print axioms gap
end
end Bridge.Workspace.Triangular.Tensor.Frame
