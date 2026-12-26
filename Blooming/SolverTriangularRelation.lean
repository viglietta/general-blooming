import SolverTriangularFixed

namespace Bridge.Workspace.Triangular.Fixed
open Complexity Rewrite Finset
open Bridge.Emit (ones)

def Seeds {X : Type} (s : X → Word) (P : X → ℕ → ℕ → ℕ) : Prop :=
  ∀ {Y : Type} {u : Y → Word} (x : Y → X) {i j : Y → ℕ},
    Space u (fun y => s (x y)) → Short u i → Short u j →
    Short u (fun y => P (x y) (i y) (j y))

variable {X : Type} {s : X → Word} {k D B L m : X → ℕ}
    {P : X → ℕ → ℕ → ℕ} {e : X → Powers} {c : X → Coefs}

theorem collapsed_access (hk : Space s (fun x => ones (k x)))
    (hm : Space s (fun x => ones (m x))) (hD : Short s D)
    (hB : Short s B) (hL : Short s L) (he : FastPowers s e) (hc : Walk.Entries s c)
    (hp : Seeds s P) (le : ∀ x, D x ≤ B x) (bd : ∀ x j, weight (k x) (P x j) ≤ B x) :
    Walk.Entries s (fun x u j => collapsed (k x) (D x) (B x) (L x) (m x)
      (e x) (c x) (P x j) u) := by
  let T := fun x => transfer (k x) (D x) (B x) (L x) (e x) (c x)
  have h : Walk.Entries s T := transfer_space hk hD hB hL he hc
  intro Y v x u j hx hu hj
  let F (y : Y) (a : ℕ) := Walk.pow (m (x y)) (T (x y)) (B (x y)+1)
    (addr (k (x y)) (B (x y)) 0 (P (x y) (j y)) % 2^m (x y))
    (terminal (k (x y)) (D (x y)) (B (x y))
      (a*(D (x y)+1)^k (x y)+u y) % 2^m (x y))
  have left : Short v (fun y => addr (k (x y)) (B (x y)) 0 (P (x y) (j y))) := by
    apply addr_space (p:=fun y => P (x y) (j y)) (hk.lift x hx) (hB.lift x hx) (Short.const v 0)
    · intro Z w y i hy hi
      exact hp (x ∘ y) (hx.lift y hy) (hj.lift y hy) hi
    · intro y i hi
      exact Nat.lt_succ_of_le ((single_le_sum (f:=P (x y) (j y))
        (fun _ _ => Nat.zero_le _) (mem_range.mpr hi)).trans (bd _ _))
  have sum : IntFamily v F := by
    intro Z w y a hy ha
    have ctx := hx.lift y hy
    have p : Walk.Entries w (fun z => T (x (y z))) := by
      intro U r z l j hz hl hj
      exact h ((x ∘ y) ∘ z) (ctx.lift z hz) hl hj
    have d := hk.lift (x ∘ y) ctx
    have M := hm.lift (x ∘ y) ctx
    have b := hB.lift (x ∘ y) ctx
    have t := hD.lift (x ∘ y) ctx
    have right := terminal_space d t b
      ((ha.mul (t.succ.radixPow d)).add (hu.lift y hy)) (fun z => le (x (y z)))
    exact p.power M b.succ ((left.lift y hy).rem (Short.two_pow M)) (right.rem (Short.two_pow M))
      (fun _ => Nat.mod_lt _ (Nat.two_pow_pos _)) (fun _ => Nat.mod_lt _ (Nat.two_pow_pos _))
  exact sum.sum (hB.succ.lift x hx)

theorem relation (hk : Space s (fun x => ones (k x))) (hD : Short s D)
    (hB : Short s B) (hL : Short s L) (he : FastPowers s e) (hc : Walk.Entries s c)
    (hp : Seeds s P) (le : ∀ x, D x ≤ B x) (bd : ∀ x j, weight (k x) (P x j) ≤ B x)
    (deg : ∀ x, ∀ i < k x, ∀ t < L x, weight (k x) (e x i t) ≤ D x) :
    ∃ f : X → ℕ → ℤ, IntFamily s f ∧ ∀ x,
      (∃ j ≤ (D x + 1)^k x, f x j ≠ 0) ∧
      ∀ z, System (k x) (D x) (L x) (e x) (c x) (1,z) →
        ∑ j ∈ range ((D x + 1)^k x + 1), (f x j : ℝ) * mon (k x) z (P x j) = 0 := by
  obtain ⟨m,hm,size⟩ := (hB.succ.mul (hB.succ.radixPow hk)).indexWidth
  have mat : Walk.Entries s (fun x u j => collapsed (k x) (D x) (B x) (L x) (m x)
      (e x) (c x) (P x j) u) := collapsed_access hk hm hD hB hL he hc hp le bd
  have count := hD.succ.radixPow hk
  obtain ⟨f,hf,spec⟩ := mat.dependence count count.succ (fun _ => Nat.lt_succ_self _)
  refine ⟨f,hf,fun x => ?_⟩
  obtain ⟨⟨j,hj,nz⟩,eq⟩ := spec x
  refine ⟨⟨j,Nat.le_of_lt_succ hj,nz⟩,fun z hz => ?_⟩
  have expand (r) := reduce _ _ _ _ _ _ _ (P x r) (le x) (bd x r) (deg x) (size x).le z hz
  simp only [expand,mul_sum]
  rw [sum_comm]
  refine sum_eq_zero fun u hu => ?_
  have row := congrArg (fun a : ℤ => (a : ℝ)) (eq u (mem_range.mp hu))
  simp only [Int.cast_sum,Int.cast_mul,Int.cast_zero] at row
  let zval := mon (k x) z (digits (D x) u)
  refine Eq.trans ?_ ((congrArg (· * zval) row).trans (zero_mul _))
  rw [sum_mul]
  exact sum_congr rfl fun _ _ => by unfold zval; ring

#print axioms collapsed_access
#print axioms relation
end Bridge.Workspace.Triangular.Fixed
