import Rig

namespace FreeNet.BitGrid

def Height (b : ℕ) (x : ℝ) : Prop :=
  ∃ p q : ℤ, q ≠ 0 ∧ |p| ≤ 2^b ∧ |q| ≤ 2^b ∧ (q : ℝ)*x = p

namespace Height
variable {b c : ℕ} {x y : ℝ}

theorem mono (a : Height b x) (le : b ≤ c) : Height c x := by
  obtain ⟨p,q,h,hp,hq,e⟩ := a
  have lt : (2:ℤ)^b ≤ 2^c := pow_le_pow_right₀ (by decide) le
  exact ⟨p,q,h,hp.trans lt,hq.trans lt,e⟩

theorem integer (n : ℤ) (h : |n| ≤ 2^b) : Height b (n : ℝ) :=
  ⟨n,1,one_ne_zero,h,by simpa using one_le_pow₀ (show (1:ℤ) ≤ 2 by decide) (n:=b),by simp⟩

theorem natural (n : ℕ) (h : n ≤ 2^b) : Height b (n : ℝ) := by
  have k : |(n:ℤ)| ≤ 2^b := by
    rw [abs_of_nonneg (by positivity : 0 ≤ (n:ℤ))]
    exact_mod_cast h
  simpa using integer _ k

theorem zero : Height 0 0 := ⟨0,1,by decide,by decide,by decide,by simp⟩
theorem one : Height 0 1 := ⟨1,1,by decide,by decide,by decide,by simp⟩
theorem two : Height 1 2 := ⟨2,1,by decide,by decide,by decide,by norm_num⟩
theorem numeral (n : ℕ) [n.AtLeastTwo] : Height n (OfNat.ofNat n) := by
  have h : (OfNat.ofNat n : ℝ) = (n : ℝ) := rfl
  rw [h]
  exact natural _ Nat.lt_two_pow_self.le

theorem neg (a : Height b x) : Height b (-x) := by
  obtain ⟨p,q,h,hp,hq,e⟩ := a
  exact ⟨-p,q,h,by simpa,hq,by simp [e]⟩

private theorem prod {p q : ℤ} (hp : |p| ≤ 2^b) (hq : |q| ≤ 2^c) :
    |p*q| ≤ 2^(b+c) := by
  rw [abs_mul,pow_add]
  exact mul_le_mul hp hq (abs_nonneg _) (by positivity)

theorem mul (a : Height b x) (d : Height c y) : Height (b+c) (x*y) := by
  obtain ⟨p,q,h,hp,hq,e⟩ := a
  obtain ⟨u,v,k,hu,hv,f⟩ := d
  refine ⟨p*u,q*v,mul_ne_zero h k,prod hp hu,prod hq hv,?_⟩
  push_cast
  rw [←e,←f]
  ring

theorem add (a : Height b x) (d : Height c y) : Height (b+c+1) (x+y) := by
  obtain ⟨p,q,h,hp,hq,e⟩ := a
  obtain ⟨u,v,k,hu,hv,f⟩ := d
  refine ⟨p*v+q*u,q*v,mul_ne_zero h k,?_,?_,?_⟩
  · have t := (abs_add_le (p*v) (q*u)).trans (add_le_add (prod hp hv) (prod hq hu))
    rw [pow_succ]
    simpa [mul_two] using t
  · exact (prod hq hv).trans (pow_le_pow_right₀ (by decide) (by omega))
  · push_cast
    rw [←e,←f]
    ring

theorem sub (a : Height b x) (d : Height c y) : Height (b+c+1) (x-y) := by
  rw [sub_eq_add_neg]
  exact a.add d.neg

theorem inv (a : Height b x) : Height b x⁻¹ := by
  by_cases h : x = 0
  · rw [h,inv_zero]
    exact zero.mono (Nat.zero_le _)
  obtain ⟨p,q,k,hp,hq,e⟩ := a
  have ne : (p:ℝ) ≠ 0 := e ▸ mul_ne_zero (by exact_mod_cast k) h
  exact ⟨q,p,by exact_mod_cast ne,hq,hp,by rw [←e,mul_inv_cancel_right₀ h]⟩

theorem div (a : Height b x) (d : Height c y) : Height (b+c) (x/y) := by
  rw [div_eq_mul_inv]
  exact a.mul d.inv

theorem pow (a : Height b x) (n : ℕ) : Height (b*n) (x^n) := by
  induction n with
  | zero => rw [mul_zero,pow_zero]; exact one
  | succ n ih => rw [Nat.mul_succ,pow_succ]; exact ih.mul a

theorem positive (a : Height b x) :
    ∃ p q : ℤ, 0 < q ∧ |p| ≤ 2^b ∧ q ≤ 2^b ∧ (q:ℝ)*x = p := by
  obtain ⟨p,q,h,hp,hq,e⟩ := a
  rcases lt_or_gt_of_ne h with s|s
  · exact ⟨-p,-q,neg_pos.mpr s,by simpa,by rwa [abs_of_neg s] at hq,by simp [e]⟩
  · exact ⟨p,q,s,hp,by rwa [abs_of_pos s] at hq,e⟩

end Height

def Grid {ι : Type} (f : ι → ℝ) (b : ℕ) : Prop :=
  ∃ d : ℕ, 0 < d ∧ d ≤ 2^b ∧ ∀ i, ∃ p : ℤ, |p| ≤ 2^b ∧ (d:ℝ)*f i = p

theorem common {ι : Type} [Fintype ι] {f : ι → ℝ} {b : ℕ}
    (h : ∀ i, Height b (f i)) : Grid f (Fintype.card ι*b) := by
  classical
  choose p q hq hp hq' eq using fun i => (h i).positive
  let D := ∏ i, q i
  have pos : 0 < D := Finset.prod_pos (fun i _ => hq i)
  have lim : D ≤ 2^(Fintype.card ι*b) := by
    rw [mul_comm,pow_mul]
    simpa using Finset.prod_le_prod₀ (s:=Finset.univ) (fun i _ => (hq i).le)
      (fun i _ => hq' i)
  refine ⟨D.toNat,by omega,?_,fun i => ?_⟩
  · exact_mod_cast (show (D.toNat:ℤ) ≤ 2^(Fintype.card ι*b) by rwa [Int.toNat_of_nonneg pos.le])
  let t := ∏ j ∈ Finset.univ.erase i, q j
  have fact : q i*t = D := Finset.mul_prod_erase _ _ (Finset.mem_univ i)
  have ht : 0 < t := Finset.prod_pos (fun j _ => hq j)
  refine ⟨p i*t,?_,?_⟩
  · have k : t ≤ (2^b : ℤ)^(Fintype.card ι - 1) := by
      have a := Finset.prod_le_prod₀ (s:=Finset.univ.erase i)
        (fun i _ => (hq i).le) (fun i _ => hq' i)
      simpa [Finset.card_erase_of_mem,Finset.mem_univ] using a
    rw [abs_mul,abs_of_pos ht,mul_comm (Fintype.card ι),pow_mul]
    have e : Fintype.card ι - 1 + 1 = Fintype.card ι :=
      Nat.sub_add_cancel (Fintype.card_pos_iff.mpr ⟨i⟩)
    exact (mul_le_mul (hp i) k ht.le (by positivity)).trans (by
      rw [←pow_succ',e])
  · have hd : (D.toNat:ℝ) = D := by exact_mod_cast Int.toNat_of_nonneg pos.le
    rw [hd,←fact]
    push_cast
    rw [←eq]
    ring

end FreeNet.BitGrid
