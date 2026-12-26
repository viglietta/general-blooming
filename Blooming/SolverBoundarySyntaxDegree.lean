import SolverBoundarySyntaxDefs

namespace FiniteDrawing.FiniteZero.Boundary.Syntax
open LeanCanny LeanCanny.ETR

variable {ι : Type} {v : (ι → ℝ) → ℕ → ℝ}

theorem substitute {f : (ℕ → ℝ) → ℝ} {d : ℕ} (hf : Degree d f)
    (hv : ∀ j, Degree 1 (fun x => v x j)) : Degree d (fun x => f (v x)) := by
  induction hf with
  | const => exact .const _
  | coord j => exact hv j
  | add _ _ a b => exact a.add b
  | mul _ _ a b => exact a.mul b
  | raise _ le a => exact a.raise le

theorem base_degree (f : Term) : Degree f.toData.size (fun z : ℕ → ℝ => f.eval z) := by
  obtain ⟨a,pos,h,deg⟩ := Reciprocal.term_degree (v:=id) Degree.coord f
  exact deg.raise (by omega)

theorem derivative_degree (f : Term) (i : ℕ) (hv : ∀ j, Degree 1 (fun x => v x j)) :
    Degree f.toData.size (fun x => (Diff.term i f).eval (v x)) :=
  substitute (Diff.degree (v:=id) (p:=f) (j:=i) (i:=i) (base_degree f) (fun _ _ => rfl)) hv

theorem total_degree {D : ℕ} (f : ℕ → Term) (n : ℕ)
    (h : ∀ i, Degree D (fun x => (f i).eval (v x))) :
    Degree D (fun x => (total f n).eval (v x)) := by
  induction n with
  | zero => exact (Degree.const _).raise (Nat.zero_le _)
  | succ n ih => exact ih.add (h n)

theorem rhs_degree (k n d : ℕ) (f : Term) (i : ℕ) (hd : f.toData.size + 2 ≤ 2*d)
    (hv : ∀ j, Degree 1 (fun x => v x j)) :
    Degree (2*d) (fun x => (rhs k n d f i).eval (v x)) := by
  have neg : Degree 0 (fun x => (Term.const (-1)).eval (v x)) := .const _
  have sum : Degree (1+f.toData.size) (fun x => (total (contribution k f) n).eval (v x)) :=
    total_degree _ _ fun j => (hv _).mul (derivative_degree f (slot k j) hv)
  have wt : Degree 0 (fun x => (factor d).eval (v x)) :=
    total_degree _ _ fun _ => .const _
  have base : Degree f.toData.size (fun x => f.eval (v x)) := substitute (base_degree f) hv
  unfold rhs
  split
  · exact (((neg.mul (hv k)).mul (derivative_degree f (slot k i) hv))).raise (by omega)
  · have left := (wt.mul base).raise (show 0+f.toData.size ≤ 0+(1+f.toData.size) by omega)
    exact ((hv k).mul (left.add (neg.mul sum))).raise (by omega)

theorem rhs_extend_degree (k n d : ℕ) (f : Term) (i : ℕ) (hd : f.toData.size + 2 ≤ 2*d)
    (m : ℕ) : Degree (2*d) (fun x : Fin m → ℝ => (rhs k n d f i).eval (Formula.extend x)) := by
  apply rhs_degree k n d f i hd (v:=Formula.extend)
  intro j
  by_cases lt : j < m
  · simp only [Formula.extend,dite_eq_left lt]
    exact .coord _
  · simp only [Formula.extend,dite_eq_right lt]
    exact (Degree.const _).raise (by decide)

#print axioms rhs_degree
#print axioms rhs_extend_degree

end FiniteDrawing.FiniteZero.Boundary.Syntax
