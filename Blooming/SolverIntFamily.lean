import SolverExactInt
import SolverShortSize

namespace Bridge.Workspace
open Complexity Finset

def IntFamily {X : Type} (s : X → Word) (f : X → ℕ → ℤ) : Prop :=
  ∀ {Y : Type} {u : Y → Word} (x : Y → X) {j : Y → ℕ},
    Space u (fun y => s (x y)) → Short u j → ExactInt u (fun y => f (x y) (j y))

namespace IntFamily
variable {X Y : Type} {s : X → Word} {t : Y → Word} {f : X → ℕ → ℤ} {n : X → ℕ}

theorem get (h : IntFamily s f) (hn : Short s n) : ExactInt s (fun x => f x (n x)) :=
  h id (Space.id s) hn

theorem lift (h : IntFamily s f) (x : Y → X) (ctx : Space t (fun y => s (x y))) :
    IntFamily t (fun y => f (x y)) := by
  intro Z u w j hw hj
  exact h (x ∘ w) (ctx.lift w hw) hj

theorem query (h : IntFamily s f) : ResidueFamily s f := by
  intro Y u x j hx hj
  exact (h x hx hj).query

theorem width (h : IntFamily s f) (hn : Short s n) :
    ∃ w, Short s w ∧ ∀ x j, j < n x → (f x j).natAbs < 2^(w x) := by
  obtain ⟨v,hv,ev⟩ := hn
  have entry := h Prod.fst (Countdown.first s) (Short.ofWord (Countdown.second s))
  obtain ⟨d,⟨w,hw,ew⟩,bound⟩ := entry.width
  obtain ⟨c,k,size⟩ := hw.length
  have full : Short s (fun x => 2^(powerBound c k (pairWords (s x) (v x)).length)) :=
    Short.two_pow (((Space.id s).pair hv).map (Short.unary_power c k))
  refine ⟨_,full,fun x j hj => ?_⟩
  have fits : j < 2^(v x).length := hj.trans (ev x ▸ counter_bound (v x))
  let z := (x,counter (v x).length j)
  have b : (f x j).natAbs < 2^(d z) := by
    simpa only [z,counter_value fits] using bound z
  apply b.trans_le
  apply Nat.pow_le_pow_right (by decide)
  rw [← ew]
  apply (counter_bound (w z)).le.trans
  apply Nat.pow_le_pow_right (by decide)
  simpa only [z,Countdown.code,pairWords_length,counter_length] using size z

theorem sum (h : IntFamily s f) (hn : Short s n) :
    ExactInt s (fun x => ∑ j ∈ range (n x), f x j) := by
  obtain ⟨w,hw,bd⟩ := width h hn
  exact ⟨ResidueFamily.sum (query h) hn,_,hn.add hw,fun x => sum_growth _ _ _ (bd x)⟩

theorem prod (h : IntFamily s f) (hn : Short s n) :
    ExactInt s (fun x => ∏ j ∈ range (n x), f x j) := by
  obtain ⟨w,hw,bd⟩ := width h hn
  exact ⟨ResidueFamily.prod (query h) hn,_,(hn.mul hw).succ,fun x => prod_growth _ _ _ (bd x)⟩

#print axioms width
#print axioms sum
#print axioms prod
end IntFamily
end Bridge.Workspace
