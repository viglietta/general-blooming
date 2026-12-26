import SolverPortRead
import SolverPortEquation

namespace Bridge.Workspace.PortChoice
open Complexity FiniteDrawing.FiniteZero Thom Param Set
open scoped Classical
noncomputable section

variable {X : Type} {s : X → Word} {a l r : X → ℝ}
    {M N D D' i : X → ℕ} {g : X → Polar.Table} {p q : X → Poly}

theorem product (P : RootList s p D) (Q : RootList s q D') :
    RootList s (fun x => p x * q x) (fun x => D x + D' x) :=
  ⟨P.coeff.mul Q.coeff, P.degree.add Q.degree,fun x => product_ne (P.nz x) (Q.nz x),
   fun x => (degree_mul_le _ _).trans (Nat.add_le_add (P.bound x) (Q.bound x))⟩

theorem pinned (Q : RootList s q D) (L : LevelCode s l) (R : LevelCode s r) :
    ∃ u d, RootList s u d ∧ ∀ x,
      (u x).eval (l x) = 0 ∧ (u x).eval (r x) = 0 ∧
      ∀ t, (q x).eval t = 0 → (u x).eval t = 0 := by
  have h : RootList s L.p L.d := ⟨L.coeff,L.degree,L.nz,L.bound⟩
  have k : RootList s R.p R.d := ⟨R.coeff,R.degree,R.nz,R.bound⟩
  refine ⟨_,_,product Q (product h k),?_⟩
  intro x
  simp only [Polynomial.eval_mul,L.zero,R.zero,zero_mul,mul_zero]
  exact ⟨trivial,trivial,fun t z => by rw [z,zero_mul]⟩

theorem exact_end {γ : X → ℝ → ℝ} (L : LevelCode s l) (R : LevelCode s r) (A : LevelCode s a)
    (lt : ∀ x, l x < r x) (side : ∀ x, a x = l x ∨ a x = r x)
    (hM : Short s M) (hN : Short s N) (hg : Walk.Entries s g)
    (nz : ∀ x, BivarNZ (M x) (N x) (g x))
    (cont : ∀ x, ContinuousOn (γ x) (Icc (l x) (r x)))
    (axis : ∀ x t, t ∈ Ioo (l x) (r x) → Bivariate (M x) (N x) (g x) t (γ x t) = 0)
    (read : ∀ v : X → ℝ, LevelCode s v → (∀ x, v x ∈ Ioo (l x) (r x)) →
      Nonempty (LevelCode s (fun x => γ x (v x)))) :
    Nonempty (LevelCode s (fun x => γ x (a x))) := by
  obtain ⟨p,d,P,law⟩ := equation (g:=g) A hM hN hg nz
  have root (x : X) : (p x).eval (γ x (a x)) = 0 := by
    have mem : a x ∈ Icc (l x) (r x) := by
      rcases side x with e|e
      · rw [e]; exact left_mem_Icc.mpr (lt x).le
      · rw [e]; exact right_mem_Icc.mpr (lt x).le

    have out : a x ∉ Ioo (l x) (r x) := by
      rcases side x with e|e <;> simp [e]
    have lim : a x ∈ closure (Ioo (l x) (r x)) := by rw [closure_Ioo (lt x).ne]; exact mem
    exact law x _ (BandLimit.one_sided out lim
      (((cont x) _ mem).mono Ioo_subset_Icc_self).tendsto (axis x))
  obtain ⟨q,e,Q,blocked⟩ := barriers (a:=a) (g:=g) P hM hN hg law
  obtain ⟨u,k,U,H⟩ := pinned Q L R
  obtain ⟨v,⟨V⟩,ok⟩ := NearCut.select U L R A (fun x => (H x).1)
    (fun x => (H x).2.1) lt side
  obtain ⟨W⟩ := read v V (fun x => (ok x).1)
  refine select P W root ?_
  intro x w cand
  exact identify (γ:=γ x) (side x) (ok x).1 (cont x) (P.nz x) (root x)
    (fun t ht sep => (H x).2.2 t (blocked x t _ (axis x t ht) sep))
    (ok x).2.1 (ok x).2.2 cand

#print axioms exact_end
end
end Bridge.Workspace.PortChoice
