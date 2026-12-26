import SolverPolyDegree
import SolverThomCount

namespace FiniteDrawing.FiniteZero.Thom
open Polynomial Filter Topology
noncomputable section

theorem eval_cont (p : Poly) : Continuous (fun x => p.eval x) := by
  simp_rw [eval_value (le_refl (natDegree p))]
  exact value_cont _ _

def Factor (p : Poly) (a : ℝ) (n : ℕ) (u : ℝ) : Prop :=
  ∃ g : ℝ → ℝ, Continuous g ∧ g a = u ∧ ∀ x, p.eval x = (x-a)^n * g x

variable {p q : Poly} {a u v : ℝ} {m n : ℕ}

theorem Factor.simple (p : Poly) (a : ℝ) : Factor p a 0 (p.eval a) :=
  ⟨fun x => p.eval x,eval_cont p,rfl,fun x => by simp⟩

theorem Factor.zero (a : ℝ) (n : ℕ) : Factor 0 a n 0 :=
  ⟨fun _ => 0,continuous_const,rfl,fun x => by simp⟩

theorem Factor.mul (h : Factor p a n u) (k : Factor q a m v) :
    Factor (p*q) a (n+m) (u*v) := by
  obtain ⟨f,hf,rfl,ef⟩ := h
  obtain ⟨g,hg,rfl,eg⟩ := k
  refine ⟨fun x => f x * g x,hf.mul hg,rfl,fun x => ?_⟩
  rw [eval_mul,ef,eg,pow_add]
  ring

theorem Factor.sub (h : Factor p a n u) (k : Factor q a n v) :
    Factor (p-q) a n (u-v) := by
  obtain ⟨f,hf,rfl,ef⟩ := h
  obtain ⟨g,hg,rfl,eg⟩ := k
  exact ⟨fun x => f x - g x,hf.sub hg,rfl,fun x => by rw [eval_sub,ef,eg,mul_sub]⟩

theorem Factor.neg (h : Factor p a n u) : Factor (-p) a n (-u) := by
  obtain ⟨f,hf,rfl,ef⟩ := h
  exact ⟨fun x => -f x,hf.neg,rfl,fun x => by rw [eval_neg,ef,mul_neg]⟩

theorem Factor.lower (h : Factor p a n u) (lt : m < n) : Factor p a m 0 := by
  obtain ⟨f,hf,rfl,ef⟩ := h
  refine ⟨fun x => (x-a)^(n-m) * f x,
    ((continuous_id.sub continuous_const).pow _).mul hf,?_,fun x => ?_⟩
  · simp only [sub_self,zero_pow (Nat.sub_ne_zero_of_lt lt),zero_mul]
  · rw [ef,← mul_assoc,← pow_add,Nat.add_sub_of_le lt.le]

theorem eq_cont {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) (a : ℝ)
    (e : ∀ x, a < x → f x = g x) : f a = g a := by
  have h : ∀ᶠ x in 𝓝[>] a, f x = g x := by
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact e x hx
  exact tendsto_nhds_unique
    ((hf.continuousAt.continuousWithinAt (s:=Set.Ioi a)).congr' h)
    (hg.continuousAt.continuousWithinAt (s:=Set.Ioi a))

theorem Factor.eq (h : Factor p a n u) (k : Factor p a n v) : u = v := by
  obtain ⟨f,hf,rfl,ef⟩ := h
  obtain ⟨g,hg,rfl,eg⟩ := k
  exact eq_cont hf hg a fun x hx =>
    mul_left_cancel₀ (pow_ne_zero n (sub_ne_zero.mpr hx.ne')) ((ef x).symm.trans (eg x))

theorem Factor.nonzero (h : Factor p a n u) (nz : u ≠ 0) : p ≠ 0 := by
  rintro rfl
  exact nz (h.eq (.zero a n))

theorem Factor.bound (h : Factor p a n u) (k : Factor p a m v) (nz : v ≠ 0) : n ≤ m :=
  le_of_not_gt fun lt => nz (k.eq (h.lower lt))

theorem Factor.order_eq (h : Factor p a n u) (k : Factor p a m v)
    (nu : u ≠ 0) (nv : v ≠ 0) : n = m :=
  le_antisymm (h.bound k nv) (k.bound h nu)

private theorem split_value (d : ℕ) (f : ℕ → ℝ) (a : ℝ) (nz : f d ≠ 0) :
    ∃ n k : ℕ, ∃ g : ℕ → ℝ, value k g a ≠ 0 ∧
      ∀ x, value d f x = (x-a)^n * value k g x := by
  induction d generalizing f with
  | zero => exact ⟨0,0,f,by simpa [value] using nz,fun _ => by simp⟩
  | succ d ih =>
    by_cases h : value (d+1) f a = 0
    · obtain ⟨q,top,e⟩ := divide d f a
      obtain ⟨n,k,g,ne,t⟩ := ih q (top ▸ nz)
      refine ⟨n+1,k,g,ne,fun x => ?_⟩
      rw [e x,h,zero_add,t,pow_succ']
      ring
    exact ⟨0,d+1,f,h,fun _ => by simp⟩

theorem poly_split (hp : p ≠ 0) (a : ℝ) :
    ∃ n k : ℕ, ∃ g : ℕ → ℝ, value k g a ≠ 0 ∧
      ∀ x, p.eval x = (x-a)^n * value k g x := by
  simp_rw [eval_value (le_refl (natDegree p))]
  exact split_value _ _ a (lc_ne hp)

structure Germ (p : Poly) (a : ℝ) where
  ord : ℕ
  unit : ℝ
  factor : Factor p a ord unit
  regular : p ≠ 0 → unit ≠ 0

def germ (p : Poly) (a : ℝ) : Germ p a := by
  apply Classical.choice
  by_cases hp : p = 0
  · subst p
    exact ⟨⟨0,0,.zero _ _,fun h => (h rfl).elim⟩⟩
  obtain ⟨n,k,g,nz,e⟩ := poly_split hp a
  exact ⟨⟨n,value k g a,⟨value k g,value_cont _ _,rfl,e⟩,fun _ => nz⟩⟩

theorem Factor.germ_eq (h : Factor p a n u) (nz : u ≠ 0) :
    (germ p a).ord = n ∧ (germ p a).unit = u := by
  have e := (germ p a).factor.order_eq h ((germ p a).regular (h.nonzero nz)) nz
  exact ⟨e,Factor.eq (e ▸ (germ p a).factor : Factor p a n (germ p a).unit) h⟩

theorem germ_root (hp : p ≠ 0) (a : ℝ) :
    0 < (germ p a).ord ↔ p.eval a = 0 := by
  constructor
  · exact fun h => (Factor.simple _ _).eq ((germ p a).factor.lower h)
  · intro h
    apply Nat.pos_of_ne_zero
    intro e
    have k : Factor p a 0 (germ p a).unit := e ▸ (germ p a).factor
    exact (germ p a).regular hp ((k.eq (Factor.simple _ _)).trans h)

end
#print axioms poly_split
#print axioms Factor.order_eq
end FiniteDrawing.FiniteZero.Thom
