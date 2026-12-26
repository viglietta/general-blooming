import SolverDegree

namespace Bridge.Workspace.Walk

structure Gate where
  i : ℕ
  j : ℕ
  r : ℕ
  t : ℕ

def start (m i j : ℕ) : Gate := ⟨i,j,m,0⟩

def child (m : ℕ) (b : Bool) (s : Gate) : Gate :=
  if s.r = 0 then
    if b then start m s.t s.j else start m s.i s.t
  else ⟨s.i,s.j,s.r-1,s.t+s.t+b.toNat⟩

def product (s : Gate) : Bool := decide (s.r = 0)

def base (M : ℕ → ℕ → ℤ) (s : Gate) := M s.i s.j

def Valid (m : ℕ) (s : Gate) :=
  s.i < 2^m ∧ s.j < 2^m ∧ s.r ≤ m ∧ s.t < 2^(m-s.r)

theorem valid_start {m i j : ℕ} (hi : i < 2^m) (hj : j < 2^m) :
    Valid m (start m i j) := by
  simp [Valid,start,hi,hj]

theorem valid_child {m : ℕ} {s : Gate} (h : Valid m s) (b : Bool) :
    Valid m (child m b s) := by
  obtain ⟨hi,hj,hr,ht⟩ := h
  unfold child
  split
  · rename_i e
    rw [e,Nat.sub_zero] at ht
    split
    · exact valid_start ht hj
    · exact valid_start hi ht
  · refine ⟨hi,hj,by simp; omega,?_⟩
    change s.t+s.t+b.toNat < 2^(m-(s.r-1))
    rw [show m-(s.r-1) = m-s.r+1 by omega, pow_succ]
    have := b.toNat_le
    omega

#print axioms valid_child
end Bridge.Workspace.Walk
