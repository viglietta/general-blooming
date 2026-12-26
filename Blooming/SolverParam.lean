import SolverRewriteStep
import SolverTensorRelation
import SolverPropagation

namespace Bridge.Workspace.Param
open Finset Radix Rewrite
noncomputable section

def rows (k n B D : ℕ) := (B+1)^k * (D+1)^n
def loc (k n B N : ℕ) (p e : ℕ → ℕ) := addr n N (pack (B+1) k p) e
def params (n B N u : ℕ) := digits B (head n N u)
def next (n B N : ℕ) (p : Powers) (u i t j : ℕ) :=
  (params n B N u j + p i t j) % (B+1)

def goal (k n B D N : ℕ) (p e : Powers) (u t : ℕ) :=
  let i := pivot n D N u - 1
  loc k n B N (next n B N p u i t) (nextExp D N i (digits N u) (e i t))

def step (k n B D N L : ℕ) (p e : Powers) (c : Coefs) (u v : ℕ) : ℤ :=
  if pivot n D N u = 0 then if u = v then 1 else 0
  else ∑ t ∈ range L, if goal k n B D N p e u t = v then c (pivot n D N u - 1) t else 0

def start (k n B M N i j : ℕ) :=
  loc k n B N (digits M (j / (N+1))) (unit i (j % (N+1)))

def matrix (k n B D M N L m i : ℕ) (p e : Powers) (c : Coefs) (a j : ℕ) :=
  Walk.pow m (step k n B D N L p e c) (N+1)
    (start k n B M N i j % 2^m) (terminal n D N a % 2^m)

def Solves (k n D L : ℕ) (p e : Powers) (c : Coefs) (T x : ℕ → ℝ) :=
  ∀ i < n, x i ^ (D+1) = ∑ t ∈ range L, (c i t : ℝ) *
    (Polar.mon k T (p i t) * Polar.mon n x (e i t))

def Degree (k n D E L : ℕ) (p e : Powers) :=
  ∀ i < n, ∀ t < L, weight n (e i t) ≤ D ∧ ∀ j < k, p i t j ≤ E

def room (k n B E N u : ℕ) :=
  head n N u < (B+1)^k ∧ weight n (digits N u) ≤ N ∧
  ∀ j < k, params n B N u j + weight n (digits N u) * E ≤ B

def measure (n D N u : ℕ) :=
  if pivot n D N u = 0 then 0 else weight n (digits N u) + 1

def val (k n B N : ℕ) (T x : ℕ → ℝ) (u : ℕ) :=
  Polar.mon k T (params n B N u) * Polar.mon n x (digits N u)

end
end Bridge.Workspace.Param
