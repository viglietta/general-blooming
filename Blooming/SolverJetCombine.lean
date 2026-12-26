import SolverJetFamily
import SolverAxisTrack

namespace Bridge.Workspace.JetFamily
open Complexity FiniteDrawing.FiniteZero.Thom Finset
open Param (AxisAccess Consistent BivarNZ)
open ScaleFamily (d lead)
open Emit (ones)
noncomputable section

variable {n M N B : ℕ} {g : Fin n → Polar.Table} {q : Fin n → ℕ → ℕ → Poly}

def bound (n M N B : ℕ) := n * (M + (N+1)*((N+1)*B))

def combined (M N : ℕ) (g : Fin n → Polar.Table) (q : Fin n → ℕ → ℕ → Poly) : Poly :=
  ∏ i, lead M N (g i) *
    ∏ r : Fin (d M N (g i)+1), ∏ s : Fin (d M N (g i)+1), q i r.val s.val

structure Valid (M N B : ℕ) (g : Fin n → Polar.Table) (q : Fin n → ℕ → ℕ → Poly) : Prop where
  nonzero : ∀ i r, r ≤ d M N (g i) → ∀ s ≤ d M N (g i), q i r s ≠ 0
  degree : ∀ i r, r ≤ d M N (g i) → ∀ s ≤ d M N (g i), natDegree (q i r s) ≤ B
  gap : ∀ i r, r ≤ d M N (g i) → ∀ s ≤ d M N (g i), ∀ t, (q i r s).eval t ≠ 0 →
    Branch.Gap (d M N (g i)) (atLevel M (g i)) t r s

private theorem fin_degree {k l : ℕ} {p : Fin k → Poly}
    (hk : k ≤ l) (h : ∀ i, natDegree (p i) ≤ B) :
    natDegree (∏ i, p i) ≤ l*B := by
  have prod := prod_degree (Companion.extend p) k B (fun i _ => Companion.degree_extend h i)
  rw [← Fin.prod_univ_eq_prod_range] at prod
  simp only [Companion.extend,dite_eq_left (Fin.isLt _),Fin.eta] at prod
  exact prod.trans (Nat.mul_le_mul_right _ hk)

private theorem fin_ne {k : ℕ} {p : Fin k → Poly} (h : ∀ i, p i ≠ 0) : (∏ i, p i) ≠ 0 :=
  prod_induction _ (fun a => a ≠ (0 : Poly)) (fun _ _ => product_ne)
    one_ne_zero (fun i _ => h i)

theorem Valid.combined_degree (ok : Valid M N B g q) :
    natDegree (combined M N g q) ≤ bound n M N B := by
  apply fin_degree le_rfl
  intro i
  apply (degree_mul_le _ _).trans
  apply Nat.add_le_add (fromCoeffs_degree _ _)
  have le := Nat.succ_le_succ (ScaleFamily.d_le M N (g i))
  exact fin_degree le fun r => fin_degree le fun s =>
    ok.degree i _ (Nat.le_of_lt_succ r.isLt) _ (Nat.le_of_lt_succ s.isLt)

theorem Valid.combined_ne (ok : Valid M N B g q) (nz : ∀ i, BivarNZ M N (g i)) :
    combined M N g q ≠ 0 :=
  fin_ne fun i => product_ne (ScaleFamily.lead_ne (nz i)) (fin_ne fun r =>
    fin_ne fun s => ok.nonzero i _ (Nat.le_of_lt_succ r.isLt) _ (Nat.le_of_lt_succ s.isLt))

private theorem each_eval {k : ℕ} {p : Fin k → Poly} {t : ℝ}
    (ne : (∏ i, p i).eval t ≠ 0) (i : Fin k) : (p i).eval t ≠ 0 := by
  rw [Polynomial.eval_prod] at ne
  exact prod_ne_zero_iff.mp ne i (mem_univ i)

theorem Valid.consistent (ok : Valid M N B g q) {I : Set ℝ} (op : IsOpen I)
    (avoid : ∀ t ∈ I, (combined M N g q).eval t ≠ 0) :
    Consistent M (fun i => d M N (g i)) g I := by
  intro i
  have own (t : ℝ) (ht : t ∈ I) :
      (lead M N (g i)).eval t ≠ 0 ∧
      (∏ r : Fin (d M N (g i)+1), ∏ s : Fin (d M N (g i)+1), q i r.val s.val).eval t ≠ 0 := by
    have v := each_eval (avoid t ht) i
    rw [Polynomial.eval_mul] at v
    exact ⟨left_ne_zero_of_mul v,right_ne_zero_of_mul v⟩
  refine stable op (fun t ht => (own t ht).1) ?_
  intro t ht r hr s hs
  exact ok.gap i r hr s hs t
    (each_eval (each_eval (own t ht).2 ⟨r,Nat.lt_succ_of_le hr⟩) ⟨s,Nat.lt_succ_of_le hs⟩)

section Machine
variable {X : Type} {s : X → Word} {n M N B : X → ℕ}
    {g : ∀ x, Fin (n x) → Polar.Table} {q : ∀ x, Fin (n x) → ℕ → ℕ → Poly}

def PairAccess (s : X → Word) (M N : X → ℕ) (g : ∀ x, Fin (n x) → Polar.Table)
    (q : ∀ x, Fin (n x) → ℕ → ℕ → Poly) : Prop :=
  ∀ {Y : Type} {u : Y → Word} (x : Y → X) (i : ∀ y, Fin (n (x y))) {r l : Y → ℕ},
    Space u (fun y => s (x y)) → Short u (fun y => (i y).val) → Short u r → Short u l →
      (∀ y, r y ≤ d (M (x y)) (N (x y)) (g (x y) (i y))) →
      (∀ y, l y ≤ d (M (x y)) (N (x y)) (g (x y) (i y))) →
      PolyAccess u (fun y => q (x y) (i y) (r y) (l y))

theorem bound_space (hn : Short s n) (hM : Short s M) (hN : Short s N) (hB : Short s B) :
    Short s (fun x => bound (n x) (M x) (N x) (B x)) :=
  hn.mul (hM.add (hN.succ.mul (hN.succ.mul hB)))

theorem combined_space (hn : Short s n) (hM : Short s M) (hN : Short s N)
    (hg : AxisAccess s g) (hq : PairAccess s M N g q) :
    PolyAccess s (fun x => combined (M x) (N x) (g x) (q x)) := by
  let size (x : X) (i : Fin (n x)) := d (M x) (N x) (g x i)+1
  let row (x : X) (i : Fin (n x)) (r : Fin (size x i)) :=
    ∏ l : Fin (size x i), q x i r.val l.val
  apply ScaleFamily.fin_prod (p:=fun x i => lead (M x) (N x) (g x i) * ∏ r, row x i r) hn
  apply Companion.Family.ofFin hn
  intro Y u x i ctx hi
  let G (y : Y) := g (x y) (i y)
  have hG : Walk.Entries u G := hg x i ctx hi
  have len : Short u (fun y => size (x y) (i y)) :=
    (ScaleFamily.d_space (g:=G) (hM.lift x ctx) (hN.lift x ctx) hG).succ
  apply (ScaleFamily.lead_space (g:=G) (hM.lift x ctx) (hN.lift x ctx) hG).mul
  apply ScaleFamily.fin_prod (p:=fun y => row (x y) (i y)) len
  apply Companion.Family.ofFin len
  intro Z v y r sub hr
  have len' := len.lift y sub
  apply ScaleFamily.fin_prod (p:=fun z (j : Fin (size (x (y z)) (i (y z)))) =>
    q (x (y z)) (i (y z)) (r z).val j.val) len'
  apply Companion.Family.ofFin len'
  intro W w z l sub' hl
  exact hq (x ∘ y ∘ z) (fun a => i (y (z a))) ((ctx.lift y sub).lift z sub')
    ((hi.lift y sub).lift z sub') (hr.lift z sub') hl
    (fun a => Nat.le_of_lt_succ (r (z a)).isLt) (fun a => Nat.le_of_lt_succ (l a).isLt)

theorem combine (hn : Space s (fun x => ones (n x))) (hM : Short s M) (hN : Short s N)
    (hB : Short s B) (hg : AxisAccess s g) (hq : PairAccess s M N g q)
    (nz : ∀ x i, BivarNZ (M x) (N x) (g x i)) (ok : ∀ x, Valid (M x) (N x) (B x) (g x) (q x)) :
    let C := fun x => combined (M x) (N x) (g x) (q x)
    let D := fun x => bound (n x) (M x) (N x) (B x)
    Short s D ∧ PolyAccess s C ∧ ∀ x, C x ≠ 0 ∧ natDegree (C x) ≤ D x ∧
      ∀ I : Set ℝ, IsOpen I → (∀ t ∈ I, (C x).eval t ≠ 0) →
        Consistent (M x) (fun i => d (M x) (N x) (g x i)) (g x) I :=
  ⟨bound_space (Short.ofUnary hn) hM hN hB,combined_space (Short.ofUnary hn) hM hN hg hq,
    fun x => ⟨(ok x).combined_ne (nz x),(ok x).combined_degree,fun _ => (ok x).consistent⟩⟩

end Machine

#print axioms combine
end
end Bridge.Workspace.JetFamily
