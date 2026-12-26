import SolverWalkTape
import SolverWalk
import SolverCircuitBound
import SolverUnary

namespace Bridge.Workspace.Walk
open Complexity GateInit
open Emit (ones)

def Entries {X : Type} (s : X → Word) (M : X → ℕ → ℕ → ℤ) : Prop :=
  ∀ {Y : Type} {u : Y → Word} (x : Y → X) {i j : Y → ℕ},
    Space u (fun y => s (x y)) → Short u i → Short u j →
    ExactInt u (fun y => M (x y) (i y) (j y))

variable {X : Type} {s : X → Word} {m k i j : X → ℕ} {M : X → ℕ → ℕ → ℤ}

theorem Entries.two_power (h : Entries s M)
    (hm : Space s (fun x => ones (m x))) (hk : Space s (fun x => ones (k x)))
    (hi : Short s i) (hj : Short s j)
    (li : ∀ x, i x < 2^(m x)) (lj : ∀ x, j x < 2^(m x)) :
    ExactInt s (fun x => pow (m x) (M x) (2^(k x)) (i x) (j x)) := by
  let a := code (m:=m) s
  let z (x : X) : Request m := ⟨x,start (m x) (i x) (j x),valid_start (li x) (lj x)⟩
  have n := Short.ofUnary hm
  have boot : Space s (fun x => a (z x)) :=
    write z (Space.id s) hm ⟨hi,hj,n,Short.const s 0⟩
  have one : Space s (fun _ => ones 1) := Space.unaryConst s 1
  have depth := hk.unaryMul (hm.unaryAdd one)
  obtain ⟨ctx,v⟩ := read (m:=m) (s:=s) id (Space.id a)
  have leaf : ExactInt a (fun r => base (M r.file) r.gate) :=
    h Request.file ctx v.row v.col
  have result := Circuit.exactInt a (fun r => base (M r.file) r.gate)
    (nextGate false) (nextGate true) (fun r => product r.gate) leaf
    (step_space n hm false) (step_space n hm true) v.remaining.zero_bit
    (next_size false) (next_size true) z _ boot depth
  apply result.change
  intro x
  exact eval_pow_map (fun r : Request m => m r.file) (fun r => M r.file)
    Request.gate nextGate (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
    (z x) (k x) (i x) (j x) rfl (li x) (lj x)

#print axioms Entries.two_power
end Bridge.Workspace.Walk
