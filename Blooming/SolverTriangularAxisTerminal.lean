import SolverTriangularAxisJet
import SolverTriangularAxisEntries
import SolverThomInteger

namespace Bridge.Workspace.Triangular.LocalAxis
open Finset Rewrite LeanCanny.ETR FiniteDrawing.FiniteZero Thom
noncomputable section

def early {i k : ℕ} (lt : k < i) (z : Fin i → ℝ) (l : Fin k) := z ⟨l.val,l.isLt.trans lt⟩

def terminal {i k : ℕ} (lt : k < i) (M N : ℕ) (c : Polar.Table) (A r : ℕ)
    (z : Fin i → ℝ) (y : ℝ) := endpoint M N (rows M c A (early lt z)) r (z ⟨k,lt⟩) y

def terminalGrid (i k M N : ℕ) (c : Polar.Table) (A r H t : ℕ) : ℤ :=
  ∑ b ∈ range (N+1), (∑ u ∈ range (M-r+1),
    intDiff (fun l => entry k M c A b l H t) r u * (digits H t k : ℤ)^u) * (digits H t i : ℤ)^b

theorem grid_eq {i k : ℕ} (lt : k < i) (M N : ℕ) (c : Polar.Table) (A r H t : ℕ) :
    terminal lt M N c A r (fun l => (digits H t l.val : ℝ)) (digits H t i : ℝ) =
      (terminalGrid i k M N c A r H t : ℝ) := by
  have eq (b : ℕ) : rows M c A (early lt (fun l => (digits H t l.val : ℝ))) b =
      fun u => (entry k M c A b u H t : ℝ) := funext fun u => entry_eval k M c A b u H t
  simp only [terminal,endpoint,terminalGrid,eq,jet_integer,Thom.value,Int.cast_sum,
    Int.cast_mul,Int.cast_pow,Int.cast_natCast]

theorem degree_value {n d D : ℕ} (g : ℕ → (Fin n → ℝ) → ℝ)
    (hg : ∀ j, Degree d (g j)) (i : Fin n) :
    Degree (d+D) (fun z : Fin n → ℝ => Thom.value D (fun j => g j z) (z i)) := by
  have base : Degree 1 (fun z : Fin n → ℝ => z i) := .coord _
  have all : ∀ r ≤ D+1, Degree (d+D) (fun z => ∑ j ∈ range r, g j z * z i ^ j) := by
    intro r
    induction r with
    | zero =>
      intro _
      simp only [range_zero,sum_empty]
      exact (Degree.const _).raise (Nat.zero_le _)
    | succ j ih =>
      intro hj
      simp only [sum_range_succ]
      exact (ih (by omega)).add ((hg j).mul ((pow_deg base j).raise (by rw [Nat.mul_one]; omega)))
  exact all _ le_rfl

theorem degree_jet {n k : ℕ} (lt : k < n) (M : ℕ) (c : Polar.Table) (A r b : ℕ) :
    Degree (k*M+M) (fun z : Fin n → ℝ =>
      jet M (rows M c A (early lt z) b) r (z ⟨k,lt⟩)) := by
  let g (u : ℕ) (z : Fin n → ℝ) := (diff^[r] (rows M c A (early lt z) b)) u
  have dg (u) : Degree (k*M) (g u) := by
    let p (l : Fin k) : Fin n := ⟨l.val,l.isLt.trans lt⟩
    have h := BoxCut.reindex (BoxCut.section_degree k 1 M c A b (u+r)) p
    simp only [g,iterate_diff]
    exact h.mul (Degree.const _)
  exact (degree_value (D:=M-r) g dg ⟨k,lt⟩).raise (Nat.add_le_add_left (Nat.sub_le _ _) _)

theorem terminal_degree {i k : ℕ} (lt : k < i) (M N : ℕ) (c : Polar.Table) (A r n : ℕ)
    (hi : i < n) : Degree (k*M+M+N) (fun z : Fin n → ℝ =>
      terminal lt M N c A r (fun l => z ⟨l.val,l.isLt.trans hi⟩) (z ⟨i,hi⟩)) := by
  exact degree_value (D:=N) _ (degree_jet (lt.trans hi) M c A r) ⟨i,hi⟩

#print axioms terminal_degree
#print axioms grid_eq
end
end Bridge.Workspace.Triangular.LocalAxis
