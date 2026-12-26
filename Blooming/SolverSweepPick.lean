import SolverSweepRows
import SolverTensorSpace
import SolverSelect

namespace FiniteDrawing.FiniteZero.Sweep.Pick
open Complexity Bridge.Workspace
noncomputable section

abbrev Matrix := ℕ → ℕ → ℤ
abbrev Cube := ℕ → ℕ → ℕ → ℤ

def row (r d : ℕ) (p : Matrix) := Walk.pick (fun i j => p j i) (d+1) r
def flat (N : ℕ) (c : Cube) (j : ℕ) := c (j/(N+1)) (N-j%(N+1))
def selected (r N d : ℕ) (c : Cube) := row (r*(N+1)) d (flat N c)
def u (r N d : ℕ) (c : Cube) := selected r N d c / (N+1)
def exp (r N d : ℕ) (c : Cube) := N - selected r N d c % (N+1)

variable {r N d : ℕ} {p : Matrix} {c : Cube}

theorem row_ok (ne : ∃ j < r, ∃ i ≤ d, p j i ≠ 0) :
    row r d p < r ∧ ∃ i ≤ d, p (row r d p) i ≠ 0 := by
  obtain ⟨j,hj,i,hi,v⟩ := ne
  obtain ⟨a,ha,live⟩ := Walk.pick_nonzero (fun i j => p j i) (d+1) r
    ⟨i,Nat.lt_succ_of_le hi,j,hj,v⟩
  exact ⟨Walk.pick_lt _ _ _ (Nat.zero_lt_of_lt hj),a,Nat.le_of_lt_succ ha,live⟩

theorem row_above (r d : ℕ) (p : Matrix) {j : ℕ}
    (top : row r d p < j) (hj : j < r) (i : ℕ) (hi : i ≤ d) : p j i = 0 :=
  Walk.pick_high (fun i j => p j i) (d+1) r i j (Nat.lt_succ_of_le hi) hj top

theorem encode (N a b : ℕ) (hb : b ≤ N) :
    let j := a*(N+1)+(N-b)
    j/(N+1) = a ∧ N-j%(N+1) = b := by
  have small : N-b < N+1 := by omega
  dsimp only
  rw [Nat.add_comm (a*_),Nat.add_mul_div_right _ _ (Nat.succ_pos _),
    Nat.div_eq_of_lt small,zero_add,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt small,
    Nat.sub_sub_self hb]
  exact ⟨rfl,rfl⟩

theorem size {a b : ℕ} (ha : a < r) (hb : b ≤ N) : a*(N+1)+(N-b) < r*(N+1) :=
  (Nat.div_lt_iff_lt_mul (Nat.succ_pos N)).mp (by rw [(encode N a b hb).1]; exact ha)

theorem pair_ok (ne : ∃ a < r, ∃ b ≤ N, ∃ i ≤ d, c a b i ≠ 0) :
    u r N d c < r ∧ exp r N d c ≤ N ∧
      (∃ i ≤ d, c (u r N d c) (exp r N d c) i ≠ 0) ∧
      ∀ b < exp r N d c, ∀ i ≤ d, c (u r N d c) b i = 0 := by
  obtain ⟨a,ha,b,hb,i,hi,v⟩ := ne
  have nz : ∃ j < r*(N+1), ∃ i ≤ d, flat N c j i ≠ 0 := by
    refine ⟨_,size ha hb,i,hi,?_⟩
    rwa [flat,(encode N a b hb).1,(encode N a b hb).2]
  obtain ⟨lt,live⟩ := row_ok nz
  have bound : u r N d c < r := (Nat.div_lt_iff_lt_mul (Nat.succ_pos N)).mpr lt
  refine ⟨bound,Nat.sub_le _ _,live,?_⟩
  intro j hj k hk
  have le : j ≤ N := hj.le.trans (Nat.sub_le _ _)
  let s := selected r N d c
  have gap : s < u r N d c*(N+1)+(N-j) := by
    have div := Nat.div_add_mod' s (N+1)
    have h : j < N-s%(N+1) := hj
    change s < s/(N+1)*(N+1)+(N-j)
    omega
  have h := row_above _ _ (flat N c) gap (size bound le) k hk
  rwa [flat,(encode N _ _ le).1,(encode N _ _ le).2] at h

variable {X : Type} {s : X → Word} {r N d : X → ℕ} {p : X → Matrix} {c : X → Cube}

theorem row_space (hp : Walk.Entries s p) (hr : Short s r) (hd : Short s d) :
    Short s (fun x => row (r x) (d x) (p x)) := by
  have swapped : Walk.Entries s (fun x i j => p x j i) := by
    intro Y v x i j ctx hi hj
    exact hp x ctx hj hi
  exact Walk.Entries.pick_column (A:=fun x i j => p x j i) swapped hd.succ hr

theorem selected_space (hc : Polar.WeightAccess s c) (hr : Short s r) (hN : Short s N)
    (hd : Short s d) : Short s (fun x => selected (r x) (N x) (d x) (c x)) := by
  have data : Walk.Entries s (fun x => flat (N x) (c x)) := by
    intro Y v x j i ctx hj hi
    have bound := hN.lift x ctx
    exact hc x ctx (hj.div bound.succ) (bound.sub (hj.rem bound.succ)) hi
  exact row_space (p:=fun x => flat (N x) (c x)) data (hr.mul hN.succ) hd

theorem ordinary (hp : Walk.Entries s p) (hr : Short s r) (hd : Short s d) :
    IntFamily s (fun x => p x (row (r x) (d x) (p x))) := by
  intro Y v x i ctx hi
  exact hp x ctx ((row_space (p:=p) hp hr hd).lift x ctx) hi

theorem distance (hc : Polar.WeightAccess s c) (hr : Short s r) (hN : Short s N)
    (hd : Short s d) : IntFamily s (fun x =>
      c x (u (r x) (N x) (d x) (c x)) (exp (r x) (N x) (d x) (c x))) := by
  intro Y v x i ctx hi
  have col := (selected_space (c:=c) hc hr hN hd).lift x ctx
  have bound := hN.lift x ctx
  exact hc x ctx (col.div bound.succ) (bound.sub (col.rem bound.succ)) hi

end
#print axioms pair_ok
#print axioms ordinary
#print axioms distance
end FiniteDrawing.FiniteZero.Sweep.Pick
