import SolverParamPower
import SolverTriangularKernel

namespace Bridge.Workspace.Triangular.Symbolic
open Rewrite Finset
noncomputable section

def multExp (D i u j : ℕ) := digits D u j + unit i 1 j

def addrOf (k n B D N i u : ℕ) :=
  Param.loc k n B N (fun _ => 0) (multExp D i u)

def raw (k n B D N L m i : ℕ) (p e : Powers) (c : Coefs) (u v a : ℕ) : ℤ :=
  Walk.pow m (Param.step k n B D N L p e c) (N+1)
    (addrOf k n B D N i u % 2^m) (terminal n D N (a*(D+1)^n+v) % 2^m)

def matrix (k n B D N L m i : ℕ) (p e : Powers) (c : Coefs)
    (T : ℕ → ℝ) (u v : ℕ) : ℝ :=
  if u < (D+1)^n then
    ∑ a ∈ range ((B+1)^k), (raw k n B D N L m i p e c u v a : ℝ) *
      Polar.mon k T (digits B a)
  else 0

def vector (n D : ℕ) (x : ℕ → ℝ) (u : ℕ) :=
  if u < (D+1)^n then Polar.mon n x (digits D u) else 0

variable {k n B D N E L m i r : ℕ} {p e : Powers} {c : Coefs} {T x : ℕ → ℝ}

theorem entry_degree (D i u j : ℕ) : multExp D i u j ≤ D+1 := by
  have a : digits D u j ≤ D := Nat.le_of_lt_succ (Nat.mod_lt _ (Nat.succ_pos D))
  unfold multExp unit
  split <;> omega

theorem init (hi : i < n) (le : D+1 ≤ N) (sum : n*D+1 ≤ N) (fit : N*E ≤ B)
    (k u : ℕ) (T x : ℕ → ℝ) :
    addrOf k n B D N i u < Param.rows k n B N ∧
    Param.room k n B E N (addrOf k n B D N i u) ∧
    Param.val k n B N T x (addrOf k n B D N i u) = x i * Polar.mon n x (digits D u) := by
  have ha : ∀ _j < k, 0 ≤ B := fun _ _ => Nat.zero_le _
  have hb : ∀ j < n, multExp D i u j ≤ N := fun j _ => (entry_degree _ _ _ _).trans le
  obtain ⟨lt,head,pa,sp⟩ := Param.place (a:=fun _ => 0) ha hb
  have wt : weight n (digits N (addrOf k n B D N i u)) ≤ N := by
    have eq : weight n (digits N (addrOf k n B D N i u)) = weight n (multExp D i u) :=
      sum_congr rfl fun j hj => sp j (mem_range.mp hj)
    have b : (∑ j ∈ range n, digits D u j) ≤ n*D := by
      simpa using (sum_le_sum (s:=range n) (fun j _ =>
        show digits D u j ≤ D from Nat.le_of_lt_succ (Nat.mod_lt _ (Nat.succ_pos _))))
    rw [eq,weight]
    simp only [multExp,sum_add_distrib]
    rw [show (∑ j ∈ range n, unit i 1 j) = 1 by simp [unit,hi]]
    exact (Nat.succ_le_succ b).trans sum
  refine ⟨lt,⟨head,wt,?_⟩,?_⟩
  · intro j hj
    change Param.params n B N (Param.loc k n B N (fun _ => 0) (multExp D i u)) j + _ ≤ B
    rw [pa _ hj,zero_add]
    exact (Nat.mul_le_mul_right _ wt).trans fit
  · rw [addrOf,Param.eval_loc (a:=fun _ => 0) ha hb]
    simp only [Polar.mon,multExp,pow_add,prod_mul_distrib]
    simp [unit,hi,mul_comm]

theorem terminal_eval {v : ℕ} (hv : v < (D+1)^n) (le : D ≤ N)
    (k B a : ℕ) (T x : ℕ → ℝ) :
    Param.val k n B N T x (terminal n D N (a*(D+1)^n+v)) =
      Polar.mon k T (digits B a) * Polar.mon n x (digits D v) := by
  let u := a*(D+1)^n+v
  have small (j : ℕ) (_ : j < n) : digits D u j ≤ N :=
    (Nat.le_of_lt_succ (Nat.mod_lt _ (Nat.succ_pos D))).trans le
  have high : head n D u = a := by
    rw [head,show u = v + a*(D+1)^n from Nat.add_comm _ _,
      Nat.add_mul_div_right _ _ (pow_pos (Nat.succ_pos D) n),Nat.div_eq_of_lt hv,zero_add]
  have low (j) (hj : j < n) : digits D u j = digits D v j := by
    have eq := Radix.get_add_pack (D+1) n (digits D v) (Nat.succ_pos _)
      (fun _ _ => Nat.mod_lt _ (Nat.succ_pos _)) a j hj
    have packed : Radix.pack (D+1) n (digits D v) = v :=
      Radix.pack_get (D+1) n v (Nat.succ_pos D) hv
    rw [packed] at eq
    exact eq
  change Param.val k n B N T x (terminal n D N u) = _
  rw [Param.val,terminal,Param.params,addr_head _ _ _ _ small,high]
  apply congrArg (_ * ·)
  exact prod_congr rfl fun j hj =>
    congrArg (x j ^ ·) ((addr_digits n N a _ small _ (mem_range.mp hj)).trans (low _ (mem_range.mp hj)))

#print axioms init
#print axioms terminal_eval
end
end Bridge.Workspace.Triangular.Symbolic
