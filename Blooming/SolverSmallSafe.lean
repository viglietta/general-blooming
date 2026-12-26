import SolverSmallScalar

noncomputable section
namespace TriangleTree.SmallTest
open Finset Bridge.Workspace Bridge.Workspace.Triangular.BoxCut
open FiniteDrawing.FiniteZero.Thom
open scoped Classical
set_option maxHeartbeats 200000

open Complexity FreeNet.Distributed.Twelve.ShellScale.Code
variable {X : Type} {s : X → Word} {f : X → ℝ}

def Safe (s : X → Word) (P : X → ℝ → Prop) :=
  ∃ t, Scalar s t ∧ ∀ x, 0 < t x ∧ ∀ δ, 0 < δ → δ ≤ t x → P x δ

namespace Safe
variable {P Q : X → ℝ → Prop}

theorem imp (h : Safe s P) (e : ∀ x δ, 0 < δ → P x δ → Q x δ) : Safe s Q := by
  obtain ⟨u,a,b⟩ := h
  exact ⟨u,a,fun x => ⟨(b x).1,fun δ p l => e x δ p ((b x).2 δ p l)⟩⟩

theorem and (a : Safe s P) (b : Safe s Q) : Safe s (fun x δ => P x δ ∧ Q x δ) := by
  obtain ⟨u,v,w⟩ := a
  obtain ⟨t,r,e⟩ := b
  let m := fun x => 1/(1/t x + 1/u x)
  refine ⟨m,(Scalar.one s).div (((Scalar.one s).div r).add ((Scalar.one s).div v)),?_⟩
  intro x
  have p := one_div_pos.mpr (w x).1
  have q := one_div_pos.mpr (e x).1
  refine ⟨one_div_pos.mpr (add_pos q p),fun δ h l => ?_⟩
  have j := one_div_lt_one_div_of_lt q (lt_add_of_pos_right _ p)
  have k := one_div_lt_one_div_of_lt p (lt_add_of_pos_left _ q)
  rw [one_div_one_div] at j k
  exact ⟨(w x).2 δ h (l.trans k.le),(e x).2 δ h (l.trans j.le)⟩

theorem linear {c b : X → ℝ} (a : Scalar s c) (d : Scalar s b) (p : ∀ x, 0 < b x) :
    Safe s (fun x δ => δ * c x < b x) := by
  refine ⟨_,d.div ((Scalar.one s).add (absolute a)),fun x => ?_⟩
  have q := add_pos_of_pos_of_nonneg one_pos (abs_nonneg (c x))
  refine ⟨div_pos (p x) q,fun δ h k => ?_⟩
  exact lt_of_lt_of_le (mul_lt_mul_of_pos_left ((le_abs_self (c x)).trans_lt (lt_one_add _)) h)
    ((le_div_iff₀ q).mp k)

theorem cap {b : X → ℝ} (d : Scalar s b) (p : ∀ x, 0 < b x) :
    Safe s (fun x δ => δ ≤ b x) := ⟨b,d,fun x => ⟨p x,fun _ _ k => k⟩⟩

#print axioms linear
#print axioms and
end Safe

end TriangleTree.SmallTest
