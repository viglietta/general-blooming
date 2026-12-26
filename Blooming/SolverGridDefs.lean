import SolverRewrite
import SolverMomentScale

namespace Bridge.Workspace.Grid
open Finset Rewrite

def exponent (k D v j : ℕ) :=
  if weight k (digits D v) ≤ D then digits D v j else 0

def kernel (k D : ℕ) (w : ℕ → ℕ → ℤ) (v u : ℕ) : ℤ :=
  ∏ j ∈ range k, coeff D w (digits D v j) (digits D u j)

def extract (k D : ℕ) (w f : ℕ → ℕ → ℤ) (i v : ℕ) : ℤ :=
  ∑ u ∈ range ((D+1)^k), f i u * kernel k D w v u

noncomputable def interpolate (k D : ℕ) (w : ℕ → ℕ → ℤ) (z f : ℕ → ℝ) : ℝ :=
  ∑ v ∈ range ((D+1)^k), (∑ u ∈ range ((D+1)^k), f u * (kernel k D w v u : ℝ)) *
    ∏ j ∈ range k, z j ^ exponent k D v j

theorem exponent_weight (k D v : ℕ) : weight k (exponent k D v) ≤ D := by
  unfold exponent
  by_cases h : weight k (digits D v) ≤ D
  · simp only [h,↓reduceIte]
  · simp only [h,↓reduceIte]
    simp [weight]

end Bridge.Workspace.Grid
