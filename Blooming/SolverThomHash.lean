import SolverThomCount
import SolverThomInteger
import SolverHash

namespace FiniteDrawing.FiniteZero.Thom
open Bridge.Workspace.SignHash
open scoped Classical
noncomputable section

def signature (d : ℕ) (f : ℕ → ℝ) (x : ℝ) (j : Fin d) := sign (jet d f (j.val+1) x)
def label (d : ℕ) (f : ℕ → ℝ) (m : ℕ) (x : ℝ) := key m (signature d f x)
def Good (d : ℕ) (f : ℕ → ℝ) (m : ℕ) :=
  Set.InjOn (label d f m) {x | value d f x = 0}
def occupied (d : ℕ) (f : ℕ → ℝ) (m i : ℕ) :=
  ∃ x, value d f x = 0 ∧ label d f m x = i
def count (d : ℕ) (f : ℕ → ℝ) (m : ℕ) :=
  ((Finset.range (width d)).filter (occupied d f m)).card

variable {d m i : ℕ} {f : ℕ → ℝ} {a b : ℝ}

theorem signature_lt (d : ℕ) (f : ℕ → ℝ) (x : ℝ) (j : Fin d) :
    signature d f x j < 3 := by
  unfold signature sign
  split_ifs <;> decide

theorem signature_injective (nz : ∃ i ≤ d, f i ≠ 0) :
    Set.InjOn (signature d f) {x | value d f x = 0} := by
  intro a ha b hb h
  by_contra ne
  obtain ⟨j,pos,le,ineq⟩ := separate nz ha hb ne
  cases j with
  | zero => omega
  | succ j => exact ineq (congrFun h ⟨j,le⟩)

theorem label_lt (pos : 0 < m) (le : m ≤ limit d) (f : ℕ → ℝ) (x : ℝ) :
    label d f m x < width d :=
  key_lt pos le _ (signature_lt d f x)

theorem label_nat (d : ℕ) (f : ℕ → ℝ) (m : ℕ) (x : ℝ) :
    label d f m x = ∑ j : Fin d, (3^j.val % m) * sign (jet d f (j.val+1) x) := rfl

theorem label_int (d : ℕ) (f : ℕ → ℝ) (m : ℕ) (x : ℝ) :
    (label d f m x : ℤ) = ∑ j : Fin d,
      ((3^j.val % m : ℕ) : ℤ) * (signed (jet d f (j.val+1) x) + 1) := by
  simp [label,key,signature,signed]

theorem exists_good (nz : ∃ i ≤ d, f i ≠ 0) :
    ∃ m, 0 < m ∧ m ≤ limit d ∧ Good d f m := by
  let S := {x | value d f x = 0}
  have fin : S.Finite := (root_count nz).1
  let := fin.fintype
  have size : Fintype.card S ≤ d := by
    rw [Set.fintypeCard_eq_ncard]
    exact (root_count nz).2
  obtain ⟨m,pos,le,sep⟩ := separates (fun x : S => signature d f x.val)
    (fun x => signature_lt d f x.val) size
  refine ⟨m,pos,le,?_⟩
  intro a ha b hb h
  exact signature_injective nz ha hb (sep ⟨a,ha⟩ ⟨b,hb⟩ h)

theorem count_image (pos : 0 < m) (le : m ≤ limit d) (f : ℕ → ℝ) :
    count d f m = (label d f m '' {x | value d f x = 0}).ncard := by
  have e : (↑((Finset.range (width d)).filter (occupied d f m)) : Set ℕ) =
      label d f m '' {x | value d f x = 0} := by
    ext i
    simp only [Finset.mem_coe,Finset.mem_filter,Finset.mem_range]
    constructor
    · exact fun h => h.2
    · rintro ⟨a,ha,rfl⟩
      exact ⟨label_lt pos le _ _,a,ha,rfl⟩
  rw [← e,Set.ncard_coe_finset]
  rfl

theorem count_sum (d : ℕ) (f : ℕ → ℝ) (m : ℕ) :
    count d f m = ∑ i ∈ Finset.range (width d), if occupied d f m i then 1 else 0 := by
  simp only [count,← Finset.sum_filter,Finset.sum_const,smul_eq_mul,mul_one]

theorem good_iff_count (nz : ∃ i ≤ d, f i ≠ 0) (pos : 0 < m) (le : m ≤ limit d) :
    Good d f m ↔ count d f m = {x | value d f x = 0}.ncard := by
  rw [count_image pos le]
  exact (Set.ncard_image_iff (root_count nz).1).symm

theorem good_iff_max (nz : ∃ i ≤ d, f i ≠ 0) (pos : 0 < m) (le : m ≤ limit d) :
    Good d f m ↔ ∀ k, 0 < k → k ≤ limit d → count d f k ≤ count d f m := by
  have upper (k : ℕ) (hk : 0 < k) (kl : k ≤ limit d) :
      count d f k ≤ {x | value d f x = 0}.ncard := by
    rw [count_image hk kl]
    exact Set.ncard_image_le (root_count nz).1
  rw [good_iff_count nz pos le]
  constructor
  · intro eq k hk kl
    exact (upper k hk kl).trans_eq eq.symm
  · intro h
    obtain ⟨k,hk,kl,good⟩ := exists_good nz
    exact le_antisymm (upper _ pos le)
      (((good_iff_count nz hk kl).mp good).symm.trans_le (h k hk kl))

theorem Good.unique (g : Good d f m) (h : occupied d f m i) :
    ∃! x, value d f x = 0 ∧ label d f m x = i := by
  obtain ⟨a,ha,e⟩ := h
  exact ⟨a,⟨ha,e⟩,fun b hb => g hb.1 ha (hb.2.trans e.symm)⟩

theorem Good.test_iff (g : Good d f m) (ha : value d f a = 0)
    (e : label d f m a = i) (P : ℝ → Prop) :
    (∃ x, value d f x = 0 ∧ label d f m x = i ∧ P x) ↔ P a := by
  constructor
  · rintro ⟨x,hx,h,p⟩
    exact (g hx ha (h.trans e.symm)) ▸ p
  · exact fun h => ⟨a,ha,e,h⟩

variable {s : Finset ℝ}

theorem Good.sum_label {A : Type} [AddCommMonoid A] (g : Good d f m)
    (roots : ∀ x, x ∈ s ↔ value d f x = 0) (ha : value d f a = 0)
    (e : label d f m a = i) (u : ℝ → A) :
    (∑ x ∈ s, if label d f m x = i then u x else 0) = u a := by
  rw [Finset.sum_eq_single_of_mem a ((roots a).mpr ha),ite_eq_left e]
  intro x hx ne
  exact ite_eq_right fun h => ne (g ((roots x).mp hx) ha (h.trans e.symm))

theorem Good.read_sign (g : Good d f m) (roots : ∀ x, x ∈ s ↔ value d f x = 0)
    (h : occupied d f m i) :
    ∃ a, value d f a = 0 ∧ label d f m a = i ∧ ∀ u : ℝ → ℝ,
      (∑ x ∈ s, if label d f m x = i then signed (u x) else 0) = signed (u a) := by
  obtain ⟨a,ha,e⟩ := h
  exact ⟨a,ha,e,fun u => g.sum_label roots ha e (fun x => signed (u x))⟩

end
#print axioms exists_good
#print axioms good_iff_max
#print axioms Good.read_sign
end FiniteDrawing.FiniteZero.Thom
