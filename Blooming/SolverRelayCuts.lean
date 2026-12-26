import SolverRelayChart

namespace Bridge.Workspace.Relay
open FiniteDrawing.FiniteZero Thom Sweep Set
open Triangular
noncomputable section

private theorem prescribe (S : Finset ℝ) :
    ∃ q : Poly, q ≠ 0 ∧ ∀ v, q.eval v = 0 ↔ v ∈ S := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨1,one_ne_zero,fun t => by simp⟩
  | @insert x S _ ih =>
    obtain ⟨p,hp,eq⟩ := ih
    refine ⟨(Polynomial.X - Polynomial.C x)*p,
      mul_ne_zero (sub_ne_zero.mpr (Polynomial.X_ne_C x)) hp,?_⟩
    intro v
    simp only [Polynomial.eval_mul,Polynomial.eval_sub,Polynomial.eval_X,
      Polynomial.eval_C,mul_eq_zero,sub_eq_zero,eq,Finset.mem_insert]

variable {X : Type} {D : Data X} (m : Books D) (a : Live D)

def admitted (v : ℝ) := (m a.val.x (index a)).Root (prior a.val) v

variable {m a}

theorem cuts (good : Good m a.val) (nz : D.p a.val.x ≠ 0)
    (cap : Menu.Captures (m a.val.x) (D.p a.val.x)) :
    ∃ q : Poly, q ≠ 0 ∧ (∀ v, q.eval v = 0 ↔ admitted m a v) ∧
      (∀ v, q.eval v = 0 → (D.p a.val.x).eval v = 0) ∧
      q.eval (height a a.val.z) = 0 ∧ q.eval (height a a.val.w) = 0 := by
  have incl : ∀ v, admitted m a v → (D.p a.val.x).eval v = 0 :=
    cap (index a) _ (good.left.pins (index a))
  have f : {v | admitted m a v}.Finite := (Band.roots nz).1.subset (fun v => incl v)
  obtain ⟨q,ne,eq⟩ := prescribe f.toFinset
  have e (v) : q.eval v = 0 ↔ admitted m a v := (eq v).trans f.mem_toFinset
  refine ⟨q,ne,e,fun v h => incl v ((e v).mp h),(e _).mpr (good.left _),(e _).mpr ?_⟩
  have mem : a.val.w ∈ region a.val := connectedComponentIn_subset _ _ good.connected
  unfold admitted
  rw [← mem.2]
  exact good.right (index a)

#print axioms cuts
end
end Bridge.Workspace.Relay
