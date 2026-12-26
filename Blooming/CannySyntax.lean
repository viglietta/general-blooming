import Mathlib.Basic.Real.Basic

private def sourceAttribution : String :=
  "Copyright (c) 2026 lean-canny contributors. All rights reserved. Released under Apache 2.0 license as described in the file licenses/CannyLICENSE. Modified for continuous blooming from LeanCanny/ETR/Syntax.lean at 970f28a5ecefc1327402ade16c068aa4b1b2c183. See licenses/CannyNotice.md for changes."

namespace LeanCanny.ETR

inductive Term where
  | const : ℤ → Term
  | var : ℕ → Term
  | add : Term → Term → Term
  | mul : Term → Term → Term
  deriving DecidableEq, Repr

namespace Term

def eval {R : Type*} [CommRing R] (env : ℕ → R) : Term → R
  | .const z => z
  | .var i => env i
  | .add a b => a.eval env + b.eval env
  | .mul a b => a.eval env * b.eval env

def arity : Term → ℕ
  | .const _ => 0
  | .var i => i + 1
  | .add a b | .mul a b => max a.arity b.arity

def rename (f : ℕ → ℕ) : Term → Term
  | .const z => .const z
  | .var i => .var (f i)
  | .add a b => .add (a.rename f) (b.rename f)
  | .mul a b => .mul (a.rename f) (b.rename f)

@[simp] theorem eval_rename {R : Type*} [CommRing R] (env : ℕ → R)
    (f : ℕ → ℕ) (t : Term) : (t.rename f).eval env = t.eval (env ∘ f) := by
  induction t <;> simp_all [rename, eval, Function.comp_def]

theorem eval_congr {R : Type*} [CommRing R] (t : Term) (env env' : ℕ → R)
    (h : ∀ i < t.arity, env i = env' i) : t.eval env = t.eval env' := by
  induction t with
  | const z => rfl
  | var i => exact h i (Nat.lt_succ_self i)
  | add a b ha hb =>
      exact congrArg₂ (· + ·)
        (ha fun i hi => h i (hi.trans_le (Nat.le_max_left ..)))
        (hb fun i hi => h i (hi.trans_le (Nat.le_max_right ..)))
  | mul a b ha hb =>
      exact congrArg₂ (· * ·)
        (ha fun i hi => h i (hi.trans_le (Nat.le_max_left ..)))
        (hb fun i hi => h i (hi.trans_le (Nat.le_max_right ..)))

end Term

inductive Formula where
  | falsum : Formula
  | eqZero : Term → Formula
  | ltZero : Term → Formula
  | not : Formula → Formula
  | and : Formula → Formula → Formula
  | or : Formula → Formula → Formula
  deriving DecidableEq, Repr

namespace Formula

def Holds (env : ℕ → ℝ) : Formula → Prop
  | .falsum => False
  | .eqZero t => t.eval env = 0
  | .ltZero t => t.eval env < 0
  | .not p => ¬ p.Holds env
  | .and p q => p.Holds env ∧ q.Holds env
  | .or p q => p.Holds env ∨ q.Holds env

def arity : Formula → ℕ
  | .falsum => 0
  | .eqZero t | .ltZero t => t.arity
  | .not p => p.arity
  | .and p q | .or p q => max p.arity q.arity

def Satisfiable (p : Formula) : Prop := ∃ env : ℕ → ℝ, p.Holds env

def rename (f : ℕ → ℕ) : Formula → Formula
  | .falsum => .falsum
  | .eqZero t => .eqZero (t.rename f)
  | .ltZero t => .ltZero (t.rename f)
  | .not p => .not (p.rename f)
  | .and p q => .and (p.rename f) (q.rename f)
  | .or p q => .or (p.rename f) (q.rename f)

@[simp] theorem holds_rename (env : ℕ → ℝ) (f : ℕ → ℕ) (p : Formula) :
    (p.rename f).Holds env ↔ p.Holds (env ∘ f) := by
  induction p <;> simp_all [rename, Holds]

theorem holds_congr (p : Formula) (env env' : ℕ → ℝ)
    (h : ∀ i < p.arity, env i = env' i) : p.Holds env ↔ p.Holds env' := by
  induction p with
  | falsum => rfl
  | eqZero t => simp only [Holds, t.eval_congr env env' h]
  | ltZero t => simp only [Holds, t.eval_congr env env' h]
  | not p hp => exact not_congr (hp h)
  | and p q hp hq =>
      exact and_congr
        (hp fun i hi => h i (hi.trans_le (Nat.le_max_left ..)))
        (hq fun i hi => h i (hi.trans_le (Nat.le_max_right ..)))
  | or p q hp hq =>
      exact or_congr
        (hp fun i hi => h i (hi.trans_le (Nat.le_max_left ..)))
        (hq fun i hi => h i (hi.trans_le (Nat.le_max_right ..)))

def extend {n : ℕ} (env : Fin n → ℝ) (i : ℕ) : ℝ :=
  if h : i < n then env ⟨i, h⟩ else 0

theorem satisfiable_iff_fin (p : Formula) :
    p.Satisfiable ↔ ∃ env : Fin p.arity → ℝ, p.Holds (extend env) := by
  constructor
  · rintro ⟨env, h⟩
    refine ⟨fun i => env i.val, (p.holds_congr env _ ?_).mp h⟩
    intro i hi
    simp [extend, hi]
  · rintro ⟨env, h⟩
    exact ⟨extend env, h⟩

@[simp] theorem not_satisfiable_falsum : ¬ falsum.Satisfiable := by
  simp [Satisfiable, Holds]

@[simp] theorem satisfiable_eqZero_zero : (eqZero (.const 0)).Satisfiable := by
  exact ⟨fun _ => 0, by simp [Holds, Term.eval]⟩

end Formula
end LeanCanny.ETR
