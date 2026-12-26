import SolverFold
import SolverShortExtra
import SolverCarry

namespace Bridge.Workspace
open Complexity

def Readable {X : Type} (s : X → Word) (a : X → ℕ) : Prop :=
  ∀ {Y : Type} {u : Y → Word} (x : Y → X) {i : Y → ℕ},
    Space u (fun y => s (x y)) → Short u i →
    Short u (fun y => digit (a (x y)) (i y))

variable {X : Type} {s : X → Word} {a b n : X → ℕ}

theorem Short.bitAt (ha : Short s a) (hn : Short s n) :
    Short s (fun x => digit (a x) (n x)) := by
  obtain ⟨w,hw,ew⟩ := ha
  obtain ⟨u,hu,eu⟩ := hn
  obtain ⟨c,k,bound⟩ := hw.length
  have t := Space.iterate (s:=fun z => z) w List.tail u hw
    (Space.poly (Emit.tail_poly polyTime_id)) hu (PolynomialBound.power c k) (by
      intro x i _
      apply le_trans _ (bound x)
      change (List.tail^[i] (w x)).length ≤ _
      induction i with
      | zero => exact le_rfl
      | succ i ih =>
        rw [Function.iterate_succ_apply',List.length_tail]
        omega)
  have half (v : Word) : Controller.value v.tail = Controller.value v / 2 := by
    cases v with
    | nil => rfl
    | cons b v =>
      rw [Controller.value,List.tail_cons]
      have := b.toNat_le
      omega
  have value (w : Word) (i : ℕ) :
      Controller.value (List.tail^[i] w) = Controller.value w / 2^i := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [Function.iterate_succ_apply',half,ih,pow_succ,Nat.div_div_eq_div_mul]
  apply ((Short.ofWord t).mod).change
  intro x
  rw [value,ew,eu]
  rfl

theorem Short.readable (h : Short s a) : Readable s a :=
  fun {_ _} x {_} hu hi => (h.lift x hu).bitAt hi

theorem Readable.lift (h : Readable s a) {Y : Type} {u : Y → Word} (x : Y → X)
    (hu : Space u (fun y => s (x y))) : Readable u (fun y => a (x y)) :=
  fun {_ _} z {_} hz hi => h (fun w => x (z w)) (hu.lift z hz) hi

theorem Readable.get (h : Readable s a) (hn : Short s n) :
    Short s (fun x => digit (a x) (n x)) := h id (Space.id s) hn

def Columns (s : X → Word) (v : X → ℕ → ℕ) : Prop :=
  ∀ {Y : Type} {u : Y → Word} (x : Y → X) {i : Y → ℕ},
    Space u (fun y => s (x y)) → Short u i →
    Short u (fun y => v (x y) (i y))

theorem Columns.output {v : X → ℕ → ℕ} (h : Columns s v) (size : ∀ x k, v x k ≤ k+2)
    (hn : Short s n) : Short s (fun x => outBit (v x) (n x)) := by
  have c : Short s (fun x => carry (v x) (n x)) := by
    apply hn.fold (v:=fun x => carry (v x)) (fun x i k => (k+v x i)/2) (Short.const s 0)
    · intro Y u x i k hu hi hk
      exact (hk.add (h x hu hi)).half
    · exact fun _ _ => rfl
    · intro x k hk
      exact carry_le fun j hj => (size x j).trans (by omega)
  exact (c.add (h id (Space.id s) hn)).mod

#print axioms Short.readable
#print axioms Columns.output
end Bridge.Workspace
