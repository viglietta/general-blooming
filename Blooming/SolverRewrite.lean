import SolverRadix

namespace Bridge.Workspace.Rewrite
open Finset Radix

def addr (k B a : ℕ) (p : ℕ → ℕ) := a*(B+1)^k + pack (B+1) k p
def head (k B u : ℕ) := u / (B+1)^k
def digits (B u : ℕ) := get (B+1) u
def weight (k : ℕ) (p : ℕ → ℕ) := ∑ j ∈ range k, p j
def allowed (k B u : ℕ) := head k B u + weight k (digits B u) ≤ B

def last (D : ℕ) (p : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | j+1 => if D < p j then j+1 else last D p j

def pivot (k D B u : ℕ) := last D (digits B u) k
def rank (k D B u : ℕ) := if pivot k D B u = 0 then 0 else B+1-head k B u

abbrev Powers := ℕ → ℕ → ℕ → ℕ
abbrev Coefs := ℕ → ℕ → ℤ

def rest (D i : ℕ) (p : ℕ → ℕ) (j : ℕ) := p j - (if j = i then D+1 else 0)
def nextExp (D B i : ℕ) (p e : ℕ → ℕ) (j : ℕ) := (rest D i p j + e j) % (B+1)

def target (k D B : ℕ) (e : Powers) (u t : ℕ) :=
  let i := pivot k D B u - 1
  addr k B (head k B u+1) (nextExp D B i (digits B u) (e i t))

def transfer (k D B L : ℕ) (e : Powers) (c : Coefs) (u v : ℕ) : ℤ :=
  if pivot k D B u = 0 then if u = v then 1 else 0
  else ∑ t ∈ range L, if target k D B e u t = v then c (pivot k D B u-1) t else 0

def terminal (k D B a : ℕ) := addr k B (head k D a) (digits D a)
def unit (i b j : ℕ) := if j = i then b else 0
def seed (k B N i a : ℕ) := addr k B (a / (N+1)) (unit i (a % (N+1)))

noncomputable def value (k B : ℕ) (z : ℝ × (ℕ → ℝ)) (u : ℕ) :=
  z.1⁻¹ ^ head k B u * ∏ j ∈ range k, z.2 j ^ digits B u j

def System (k D L : ℕ) (e : Powers) (c : Coefs) (z : ℝ × (ℕ → ℝ)) :=
  0 < z.1 ∧ ∀ i < k, z.1 * z.2 i ^ (D+1) =
    ∑ t ∈ range L, (c i t : ℝ) * ∏ j ∈ range k, z.2 j ^ e i t j

end Bridge.Workspace.Rewrite
