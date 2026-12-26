import SolverSpecialize
import SolverSelect

namespace Bridge.Workspace.Walk

def topRow (c : ℕ → ℤ) (M N : ℕ) := pick (fun b a => c (a*(N+1)+b)) (N+1) (M+1)

theorem top_lt (c : ℕ → ℤ) (M N : ℕ) : topRow c M N < M+1 :=
  pick_lt _ _ _ (by omega)

theorem specialize_at {ι : Type} {R : Set (ℝ × (ι → ℝ))}
    (pos : ∀ p ∈ R, 0 < p.1) (i : ι) {M N : ℕ}
    (c : Fin (M+1) → Fin (N+1) → ℝ) (A : Fin (M+1))
    (above : ∀ a : Fin (M+1), A.val < a.val → ∀ b, c a b = 0)
    (rel : ∀ p ∈ R, (∑ a, ∑ b, c a b * ((p.1⁻¹)^a.val * (p.2 i)^b.val)) = 0) :
    ∀ x, ((0:ℝ),x) ∈ closure R → (∑ b, c A b * (x i)^b.val) = 0 := by
  let Q (p : ℝ × (ι → ℝ)) :=
    ∑ a, ∑ b, c a b * (p.1^(A.val-a.val) * (p.2 i)^b.val)
  have cont : Continuous Q :=
    continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun b _ =>
      continuous_const.mul ((continuous_fst.pow _).mul
        (((continuous_apply i).comp continuous_snd).pow _))
  have sub : R ⊆ {p | Q p = 0} := by
    intro p hp
    change Q p = 0
    calc
      Q p = p.1^A.val * (∑ a, ∑ b, c a b * ((p.1⁻¹)^a.val * (p.2 i)^b.val)) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro a _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro b _
        rcases le_or_gt a.val A.val with le|gt
        · rw [pow_sub₀ p.1 (pos p hp).ne' le,inv_pow]
          ring
        · simp [above a gt b]
      _ = 0 := by rw [rel p hp,mul_zero]
  intro x hx
  have eq : Q (0,x) = 0 := closure_minimal sub (isClosed_eq cont continuous_const) hx
  unfold Q at eq
  rw [Finset.sum_eq_single A] at eq
  · simpa using eq
  · intro a _ neq
    apply Finset.sum_eq_zero
    intro b _
    rcases lt_or_gt_of_ne (show a.val ≠ A.val from fun e => neq (Fin.ext e)) with lt|gt
    · simp [zero_pow (Nat.sub_pos_of_lt lt).ne']
    · simp [above a gt b]
  · simp

theorem top_spec {ι : Type} {R : Set (ℝ × (ι → ℝ))}
    (pos : ∀ p ∈ R, 0 < p.1) (i : ι) {M N : ℕ} (c : ℕ → ℤ)
    (ne : ∃ a : Fin (M+1), ∃ b : Fin (N+1), c (a.val*(N+1)+b.val) ≠ 0)
    (rel : ∀ p ∈ R, (∑ a : Fin (M+1), ∑ b : Fin (N+1),
      (c (a.val*(N+1)+b.val) : ℝ) * ((p.1⁻¹)^a.val * (p.2 i)^b.val)) = 0) :
    (∃ b : Fin (N+1), c (topRow c M N*(N+1)+b.val) ≠ 0) ∧
    ∀ x, ((0:ℝ),x) ∈ closure R →
      (∑ b : Fin (N+1), (c (topRow c M N*(N+1)+b.val) : ℝ) * (x i)^b.val) = 0 := by
  let D := fun b a => c (a*(N+1)+b)
  constructor
  · obtain ⟨a,b,hab⟩ := ne
    obtain ⟨t,ht,hn⟩ := pick_nonzero D (N+1) (M+1) ⟨b.val,b.isLt,a.val,a.isLt,hab⟩
    exact ⟨⟨t,ht⟩,hn⟩
  · refine specialize_at (M:=M) (N:=N) pos i (fun a b => (D b.val a.val : ℝ))
      ⟨topRow c M N,top_lt c M N⟩ ?_ rel
    intro a ha b
    rw [pick_high D _ _ _ _ b.isLt a.isLt ha,Int.cast_zero]

#print axioms top_spec
end Bridge.Workspace.Walk

namespace Bridge.Workspace
open Complexity Walk
variable {X : Type} {s : X → Word} {c : X → ℕ → ℤ} {M N : X → ℕ}

theorem IntFamily.top_index (hc : IntFamily s c) (hM : Short s M) (hN : Short s N) :
    Short s (fun x => topRow (c x) (M x) (N x)) := by
  have e : Entries s (fun x b a => c x (a*(N x+1)+b)) := by
    intro Y u x b a hx hb ha
    exact hc x hx ((ha.mul (hN.succ.lift x hx)).add hb)
  exact e.pick_column hN.succ hM.succ

theorem IntFamily.top_row (hc : IntFamily s c) (hM : Short s M) (hN : Short s N) :
    IntFamily s (fun x b => c x (topRow (c x) (M x) (N x)*(N x+1)+b)) := by
  intro Y u x b hx hb
  exact hc x hx ((((hc.top_index hM hN).mul hN.succ).lift x hx).add hb)

#print axioms IntFamily.top_row
end Bridge.Workspace
