import SolverTensorMachine

namespace Bridge.Workspace.Polar
open FiniteDrawing.FiniteZero.Thom Complexity Walk Finset
open Emit (ones)
noncomputable section

variable {X : Type} {s : X → Word} {k d : X → ℕ} {P : ∀ x, Fin (k x) → Poly}

def Roots {k : ℕ} (p : Fin k → Poly) (z : ℕ → ℝ) :=
  ∀ i : Fin k, (p i).eval (z i.val) = 0

theorem common (hk : Space s (fun x => ones (k x))) (hd : Short s d) (pos : ∀ x, 0 < d x)
    (h : Companion.Family s P) (dp : ∀ x i, natDegree (P x i) ≤ d x)
    (nz : ∀ x i, P x i ≠ 0) :
    ∃ c, Entries s c ∧ ∀ x, Valid (k x) (extent (k x) (d x)) (order (k x) (d x))
      (c x) (Roots (P x)) := by
  have b := Companion.B_space h (Short.ofUnary hk) hd dp
  have ne (x) := Companion.B_ne (h.integral x) (nz x)
  obtain ⟨c,hc,e⟩ := construct hk hd pos b ne
    (W:=fun x => cube (P x) (d x)) (cube_space h (Short.ofUnary hk) hd dp)
  refine ⟨c,hc,fun x => ⟨(e x).1,fun z roots => (e x).2 z ?_⟩⟩
  intro i hi a ha
  simp only [cube,dite_eq_left hi]
  exact Companion.scaled ⟨i,hi⟩ (h.integral x _) (dp x _) (roots _) ha

#print axioms common
end
end Bridge.Workspace.Polar
