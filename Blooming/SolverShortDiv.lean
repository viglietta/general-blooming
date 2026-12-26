import SolverBoundedFold
import SolverShortExtra

namespace Bridge.Workspace.Short
open Complexity
variable {X : Type} {s : X → Word} {a b e : X → ℕ}

theorem div_step (b k : ℕ) :
    (k+1) / b = if (k / b + 1) * b = k+1 then k / b + 1 else k / b := by
  by_cases z : b = 0
  · simp [z]
  have hb := Nat.pos_of_ne_zero z
  have next : k < (k / b + 1) * b :=
    (Nat.div_lt_iff_lt_mul hb).mp (Nat.lt_succ_self _)
  split
  · rename_i eq
    rw [← eq,Nat.mul_div_cancel _ hb]
  · rename_i ne
    have upper : (k+1) / b < k / b + 1 := (Nat.div_lt_iff_lt_mul hb).mpr (by omega)
    have lower : k / b ≤ (k+1) / b := Nat.div_le_div_right (Nat.le_succ k)
    omega

theorem div (ha : Short s a) (hb : Short s b) : Short s (fun x => a x / b x) := by
  apply ha.fold (v := fun x k => k / b x)
    (fun x k q => if (q+1) * b x = k+1 then q+1 else q)
  · exact (const s 0).change fun _ => (Nat.zero_div _).symm
  · intro Y u x k q ctx hk hq
    have test := (hq.succ.mul (hb.lift x ctx)).eq_bit hk.succ
    exact (cond test hq.succ hq).change fun _ => by simp
  · exact fun x k => div_step (b x) k
  · exact fun x k le => (Nat.div_le_self _ _).trans (by omega)

theorem rem (ha : Short s a) (hb : Short s b) : Short s (fun x => a x % b x) := by
  apply (ha.sub (hb.mul (ha.div hb))).change
  intro x
  have := Nat.mod_add_div (a x) (b x)
  omega

theorem powRem (ha : Short s a) (he : Short s e) (hb : Short s b)
    (pos : ∀ x, 0 < b x) : Short s (fun x => a x ^ e x % b x) := by
  apply he.boundedFold hb (v := fun x k => a x ^ k % b x) (fun x _ r => r * a x % b x)
  · exact ((const s 1).rem hb).change fun _ => by simp
  · intro Y u x k r ctx _ hr
    exact (hr.mul (ha.lift x ctx)).rem (hb.lift x ctx)
  · intro x k
    rw [pow_succ,Nat.mod_mul_mod]
  · exact fun x _ _ => (Nat.mod_lt _ (pos x)).le

#print axioms div
#print axioms rem
#print axioms powRem
end Bridge.Workspace.Short
