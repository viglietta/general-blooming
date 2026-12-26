import SolverAlternating
import SolverDigits
import Mathlib.Tactic.Linarith

namespace Bridge.Workspace

def residueTerm (n : ℕ) (a : ℤ) (i : ℕ) :=
  (((-1:ℤ)^i * a * (Nat.choose n i : ℤ)) % ((n+1+i:ℕ):ℤ)).toNat

def signSum (n : ℕ) (a : ℤ) :=
  ∑ i ∈ Finset.range (n+1), (residueTerm n a i * 2^(4*n+6)) / (n+1+i)

private theorem residue_exact (n : ℕ) (a : ℤ) :
    ∃ k : ℤ, (∑ i ∈ Finset.range (n+1), (residueTerm n a i : ℝ) / ((n+1+i:ℕ):ℝ)) =
      (k : ℝ) + (a : ℝ) / (modulus n : ℝ) := by
  let p (i : ℕ) := (-1:ℤ)^i * a * (Nat.choose n i : ℤ)
  let q (i : ℕ) := p i / ((n+1+i:ℕ):ℤ)
  have single (i : ℕ) : (residueTerm n a i : ℝ) / ((n+1+i:ℕ):ℝ) =
      -(q i : ℝ) + (a : ℝ) *
       ((-1:ℝ)^i * (Nat.choose n i : ℝ) / ((n+1+i:ℕ):ℝ)) := by
    have hi : 0 < ((n+1+i:ℕ):ℝ) := by positivity
    have e : (residueTerm n a i : ℤ) + ((n+1+i:ℕ):ℤ) * q i = p i := by
      change ((p i % ((n+1+i:ℕ):ℤ)).toNat : ℤ) + _ = _
      rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by positivity))]
      exact Int.emod_add_mul_ediv _ _
    have er := congrArg (fun z : ℤ => (z : ℝ)) e
    simp only [p,Int.cast_add,Int.cast_mul,Int.cast_natCast,Int.cast_pow,
      Int.cast_neg,Int.cast_one] at er
    field_simp
    linarith
  refine ⟨-(∑ i ∈ Finset.range (n+1), q i),?_⟩
  simp_rw [single]
  rw [Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum,
    alternating n (n+1) (by omega), Int.cast_neg, Int.cast_sum]
  unfold modulus
  ring

private theorem rounded (x m : ℕ) (hm : 0 < m) :
    ((x / m : ℕ) : ℝ) ≤ (x : ℝ) / (m : ℝ) ∧
      (x : ℝ) / (m : ℝ) ≤ ((x / m : ℕ) : ℝ) + 1 := by
  have hp : 0 < (m : ℝ) := by exact_mod_cast hm
  rw [le_div_iff₀ hp, div_le_iff₀ hp]
  refine ⟨by exact_mod_cast Nat.div_mul_le_self x m, ?_⟩
  have e := Nat.mod_add_div x m
  have u := Nat.mod_lt x hm
  have v : x ≤ (x / m + 1) * m := by
    rw [Nat.add_mul,Nat.one_mul,Nat.mul_comm (x / m)]
    omega
  exact_mod_cast v

private theorem rounded_sum (n : ℕ) (a : ℤ) :
    ∃ k : ℤ, ((signSum n a : ℤ) - k * 2^(4*n+6)) * (modulus n : ℤ) ≤ a * 2^(4*n+6) ∧
      a * 2^(4*n+6) ≤
        ((signSum n a : ℤ) - k * 2^(4*n+6) + ((n+1:ℕ):ℤ)) * (modulus n : ℤ) := by
  obtain ⟨k,hk⟩ := residue_exact n a
  let r (i : ℕ) := (residueTerm n a i : ℝ) / ((n+1+i:ℕ):ℝ) * 2^(4*n+6)
  let z (i : ℕ) := residueTerm n a i * 2^(4*n+6) / (n+1+i)
  have each (i : ℕ) : (z i : ℝ) ≤ r i ∧ r i ≤ (z i : ℝ) + 1 := by
    unfold r z
    rw [div_mul_eq_mul_div]
    simpa only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] using
      rounded (residueTerm n a i * 2^(4*n+6)) (n+1+i) (by omega)
  have low := Finset.sum_le_sum (s:=Finset.range (n+1)) fun i _ => (each i).1
  have high := Finset.sum_le_sum (s:=Finset.range (n+1)) fun i _ => (each i).2
  have eq : (∑ i ∈ Finset.range (n+1), r i) =
      (k : ℝ) * 2^(4*n+6) + ((a : ℝ) * 2^(4*n+6)) / (modulus n : ℝ) := by
    unfold r
    rw [← Finset.sum_mul,hk,add_mul,div_mul_eq_mul_div]
  rw [← Nat.cast_sum,eq] at low
  rw [Finset.sum_add_distrib,← Nat.cast_sum,eq,Finset.sum_const,Finset.card_range,
    nsmul_eq_mul,mul_one] at high
  have hb : 0 < (modulus n : ℝ) := by
    exact_mod_cast lt_of_lt_of_le (by positivity) (modulus_lower n)
  have L := (le_div_iff₀ hb).mp (sub_le_iff_le_add'.mpr low)
  have U := (div_le_iff₀ hb).mp (le_sub_iff_add_le'.mpr high)
  rw [add_sub_right_comm] at U
  refine ⟨k,?_,?_⟩
  · exact_mod_cast L
  · exact_mod_cast U

private theorem digit_quotient {x j : ℕ} {q : ℤ}
    (l : q * 2^j ≤ (x:ℤ)) (h : (x:ℤ) < (q+1)*2^j) :
    (digit x j : ℤ) = q % 2 := by
  have hp : 0 < (2:ℤ)^j := by positivity
  have hq : (x:ℤ) / 2^j = q := by
    have a := (Int.le_ediv_iff_mul_le hp).mpr l
    have b := (Int.ediv_lt_iff_lt_mul hp).mpr h
    omega
  rw [← hq]
  unfold digit
  norm_cast

private theorem leading_bit (x j : ℕ) (a k B m : ℤ)
    (hB : 1 ≤ B) (hm : 2 * (m*B) < 2^j) (ha : a ≠ 0)
    (hl : -B < 4*a) (hr : 4*a < B)
    (l : ((x:ℤ) - k * 2^(j+1)) * B ≤ a * 2^(j+1))
    (r : a * 2^(j+1) ≤ ((x:ℤ) - k * 2^(j+1) + m) * B) :
    digit x j = 1 ↔ a < 0 := by
  let t := (2:ℤ)^j
  let d := (x:ℤ) - k * (t*2)
  rw [pow_succ] at l r
  change d * B ≤ a * (t*2) at l
  change a * (t*2) ≤ (d + m) * B at r
  have ht : 0 < t := by unfold t; positivity
  have hb : 0 < B := hB
  have mm : 2 * (m*B) < t * B :=
    hm.trans_le (by simpa using mul_le_mul_of_nonneg_left hB ht.le)
  by_cases hn : a < 0
  · have ld : -t < d := by
      apply lt_of_mul_lt_mul_right _ hb.le
      linarith only [mul_lt_mul_of_pos_right hl ht,r,mm]
    have hd : d < 0 := by
      apply lt_of_mul_lt_mul_right _ hb.le
      linarith only [l,mul_neg_of_neg_of_pos hn ht]
    have eq := digit_quotient (x:=x) (j:=j) (q:=2*k-1)
      (by change (2*k-1) * t ≤ (x:ℤ); unfold d at ld; linarith only [ld])
      (by change (x:ℤ) < (2*k-1+1) * t; unfold d at hd; linarith only [hd])
    omega
  · have ld : 0 ≤ d := by
      have hp : 1 ≤ a := by omega
      apply le_of_mul_le_mul_right _ hb
      change 2 * (m*B) < t at hm
      linarith only [r,ht,hm,mul_le_mul_of_nonneg_right hp ht.le]
    have hd : d < t := by
      apply lt_of_mul_lt_mul_right _ hb.le
      linarith only [l,ht,mul_lt_mul_of_pos_right hr ht,hb,mm,
        mul_pos ht hb]
    have eq := digit_quotient (x:=x) (j:=j) (q:=2*k)
      (by change (2*k) * t ≤ (x:ℤ); unfold d at ld; linarith only [ld])
      (by change (x:ℤ) < (2*k+1) * t; unfold d at hd; linarith only [hd])
    omega

theorem sign_digit (n : ℕ) (a : ℤ) (ha : 4*a.natAbs < 2^n) :
    digit (signSum n a) (4*n+5) = 1 ↔ a < 0 := by
  by_cases hz : a = 0
  · subst a
    simp [signSum,residueTerm,digit]
  obtain ⟨k,l,r⟩ := rounded_sum n a
  have hB := ha.trans_le (modulus_lower n)
  have hm : 2 * ((n+1) * modulus n) < 2^(4*n+5) := by
    calc
      _ ≤ 2 * (2^n * 2^(3*n+1)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul Nat.lt_two_pow_self (modulus_upper n))
      _ = 2^(4*n+2) := by rw [← pow_add, ← pow_succ', show n+(3*n+1)+1 = 4*n+2 by omega]
      _ < _ := Nat.pow_lt_pow_right (by decide) (by omega)
  exact leading_bit _ _ a k (modulus n) ((n+1:ℕ):ℤ)
    (by omega) (by exact_mod_cast hm) hz (by omega) (by omega) l r

#print axioms sign_digit

end Bridge.Workspace
