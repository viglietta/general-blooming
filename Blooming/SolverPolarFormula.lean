import SolverPolarCatalog
import SolverRationalLogic

namespace Bridge.Workspace
open Complexity
open scoped Classical

theorem Short.exists_lt {X : Type} {s : X → Word} {n : X → ℕ}
    (hn : Short s n) (P : X → ℕ → Prop)
    (test : ∀ {Y : Type} {u : Y → Word} (x : Y → X) {j : Y → ℕ},
      Space u (fun y => s (x y)) → Short u j →
        Space u (fun y => [decide (P (x y) (j y))])) :
    Space s (fun x => [decide (∃ i < n x, P x i)]) := by
  let seen (x : X) (j : ℕ) := if ∃ i < j, P x i then 1 else 0
  have h : Short s (fun x => seen x (n x)) := by
    apply hn.boundedFold (Short.const s 1) (v:=seen) (fun x j a => if P x j then 1 else a)
    · exact (Short.const s 0).change fun _ => by simp [seen]
    · intro Y u x j a hx hj ha
      exact (Short.cond (test x hx hj) (Short.const u 1) ha).change fun _ => by simp
    · intro x j
      have e : (∃ i < j+1, P x i) ↔ (∃ i < j, P x i) ∨ P x j := by
        constructor
        · rintro ⟨i,hi,hp⟩
          rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|lt
          · exact .inr hp
          · exact .inl ⟨i,lt,hp⟩
        · rintro (⟨i,hi,hp⟩|hp)
          · exact ⟨i,Nat.lt_succ_of_lt hi,hp⟩
          · exact ⟨j,Nat.lt_succ_self _,hp⟩
      simp only [seen,e]
      by_cases b : P x j <;> simp [b]
    · intro x j _
      unfold seen
      split <;> decide
  apply (h.eq_bit (Short.const s 1)).change
  intro x
  simp [seen]

namespace Polar
open FiniteDrawing.FiniteZero Thom LeanCanny.ETR
open Bridge.Emit (ones)
variable {X : Type} {s : X → Word} {k M N a : X → ℕ} {c : X → Table} {f : X → Formula}

theorem reads (hk : Space s (fun x => ones (k x))) (hm : Short s M)
    (hn : Short s N) (hc : Walk.Entries s c) (ha : Short s a) :
    Rational.Reads s (fun x => point (k x) (M x) (N x) (c x) (a x)) := by
  constructor
  intro Y u x t hx ht
  have e : Walk.Entries u (fun y => c (x y)) := by
    intro Z v y i j hy hi hj
    exact hc (x ∘ y) (hx.lift y hy) hi hj
  exact term_space (k:=fun y => k (x y)) (c:=fun y => c (x y))
    (hk.lift x hx) (hm.lift x hx) (hn.lift x hx) e (ha.lift x hx) ht

theorem formula_space (hk : Space s (fun x => ones (k x))) (hm : Short s M)
    (hn : Short s N) (hc : Walk.Entries s c) (ha : Short s a)
    (hf : Space s (fun x => (f x).toData.toBits)) :
    Space s (fun x => [decide ((f x).Holds (point (k x) (M x) (N x) (c x) (a x)))]) :=
  (reads hk hm hn hc ha).formula hf

theorem search_space (hk : Space s (fun x => ones (k x))) (hm : Short s M)
    (hn : Short s N) (hc : Walk.Entries s c)
    (hf : Space s (fun x => (f x).toData.toBits)) :
    Space s (fun x => [decide (∃ a < count (k x) (M x) (N x),
      (f x).Holds (point (k x) (M x) (N x) (c x) a))]) := by
  apply (count_space hk hm hn).exists_lt
    (fun x a => (f x).Holds (point (k x) (M x) (N x) (c x) a))
  intro Y u x a hx ha
  have e : Walk.Entries u (fun y => c (x y)) := by
    intro Z v y i j hy hi hj
    exact hc (x ∘ y) (hx.lift y hy) hi hj
  exact formula_space (k:=fun y => k (x y)) (c:=fun y => c (x y)) (f:=fun y => f (x y))
    (hk.lift x hx) (hm.lift x hx) (hn.lift x hx) e ha (hf.lift x hx)

#print axioms reads
#print axioms formula_space
#print axioms search_space
end Polar
end Bridge.Workspace
