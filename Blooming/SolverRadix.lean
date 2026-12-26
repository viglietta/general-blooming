import SolverDegree

namespace Bridge.Workspace.Radix
open Finset

def pack (b k : ℕ) (p : ℕ → ℕ) := ∑ i ∈ range k, p i * b^i
def get (b v i : ℕ) := (v / b^i) % b

theorem pack_succ (b k : ℕ) (p : ℕ → ℕ) :
    pack b (k+1) p = pack b k p + p k * b^k := sum_range_succ _ _

theorem pack_lt (b k : ℕ) (p : ℕ → ℕ) (_hb : 0 < b) (hp : ∀ i < k, p i < b) :
    pack b k p < b^k := by
  induction k with
  | zero => simp [pack]
  | succ k ih =>
    rw [pack_succ,pow_succ',Nat.add_comm]
    have low := ih (fun i hi => hp _ (Nat.lt_succ_of_lt hi))
    apply lt_of_lt_of_le (Nat.add_lt_add_left low (p k * b^k))
    rw [← Nat.succ_mul]
    exact Nat.mul_le_mul_right _ (hp k (Nat.lt_succ_self _))

theorem add_pack_lt (b k : ℕ) (p : ℕ → ℕ) (hb : 0 < b) (hp : ∀ i < k, p i < b)
    {a r : ℕ} (ha : a < r) : a*b^k + pack b k p < r*b^k := by
  apply lt_of_lt_of_le (Nat.add_lt_add_left (pack_lt b k p hb hp) (a*b^k))
  rw [← Nat.succ_mul]
  exact Nat.mul_le_mul_right _ ha

theorem div_add_pack (b k : ℕ) (p : ℕ → ℕ) (hb : 0 < b) (hp : ∀ i < k, p i < b)
    (a : ℕ) : (a*b^k + pack b k p) / b^k = a := by
  rw [Nat.add_comm,Nat.add_mul_div_right _ _ (pow_pos hb k),
    Nat.div_eq_of_lt (pack_lt b k p hb hp),Nat.zero_add]

theorem get_add_pack (b k : ℕ) (p : ℕ → ℕ) (hb : 0 < b) (hp : ∀ i < k, p i < b)
    (a i : ℕ) (hi : i < k) : get b (a*b^k + pack b k p) i = p i := by
  induction k generalizing a with
  | zero => omega
  | succ k ih =>
    have low : ∀ j < k, p j < b := fun j hj => hp j (Nat.lt_succ_of_lt hj)
    rw [pack_succ,pow_succ',← Nat.mul_assoc,Nat.add_comm (pack b k p),
      ← Nat.add_assoc,← Nat.add_mul]
    by_cases e : i = k
    · rw [e,get,div_add_pack b k p hb low,Nat.mul_add_mod_self_right,
        Nat.mod_eq_of_lt (hp k (Nat.lt_succ_self _))]
    exact ih low _ (by omega)

theorem get_pack (b k : ℕ) (p : ℕ → ℕ) (hb : 0 < b) (hp : ∀ i < k, p i < b)
    (i : ℕ) (hi : i < k) : get b (pack b k p) i = p i := by
  simpa using get_add_pack b k p hb hp 0 i hi

theorem pack_get_mod (b k v : ℕ) : pack b k (get b v) = v % b^k := by
  induction k with
  | zero => simp [pack,Nat.mod_one]
  | succ k ih =>
    rw [pack_succ,ih,get,pow_succ,Nat.mod_mul,Nat.mul_comm (v / b^k % b)]

theorem pack_get (b k v : ℕ) (_hb : 0 < b) (hv : v < b^k) :
    pack b k (get b v) = v := by
  rw [pack_get_mod,Nat.mod_eq_of_lt hv]

theorem unpack (b k v : ℕ) :
    (v / b^k)*b^k + pack b k (get b v) = v := by
  rw [pack_get_mod,Nat.mul_comm,Nat.add_comm,Nat.mod_add_div]

#print axioms pack_lt
#print axioms get_add_pack
#print axioms pack_get
#print axioms unpack
end Bridge.Workspace.Radix
