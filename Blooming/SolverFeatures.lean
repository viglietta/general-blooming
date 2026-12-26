import SolverDegree
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace FiniteDrawing.FiniteZero.Features
open Finset
variable {α ι R : Type} [Field R] [CharZero R]

omit [CharZero R] in
private theorem selector {p t : ℤ} (hp : p = -1 ∨ p = 0 ∨ p = 1)
    (ht : t = -1 ∨ t = 0 ∨ t = 1) (x y : R) :
    (if p = t then 2*(x*y) else 0) =
      (if t = 0 then (2 : R) else 0) * (x*y) +
      (t : R) * (x * ((p : R)*y)) +
      (if t = 0 then (-2 : R) else 1) * (x * ((p : R) * ((p : R)*y))) := by
  rcases hp with rfl|rfl|rfl <;> rcases ht with rfl|rfl|rfl <;> norm_num <;> ring

variable (σ : α → ι → ℤ)
    (ternary : ∀ a i, σ a i = -1 ∨ σ a i = 0 ∨ σ a i = 1)
    (u : α → R)

def Vanishes (s : Finset α) (k : ℕ) : Prop :=
  ∀ l : List ι, l.length ≤ 2*k → ∑ a ∈ s, u a * ((l.map (σ a)).prod : ℤ) = 0

include ternary in
theorem restrict {s : Finset α} {k : ℕ} (h : Vanishes σ u s (k+1)) (i : ι) (b : α) :
    Vanishes σ u (s.filter (fun a => σ a i = σ b i)) k := by
  intro l hl
  have h0 := h l (by omega)
  have h1 := h (i :: l) (by simp only [List.length_cons]; omega)
  have h2 := h (i :: i :: l) (by simp only [List.length_cons]; omega)
  simp only [List.map_cons,List.prod_cons,Int.cast_mul] at h1 h2
  apply mul_left_cancel₀ (show (2 : R) ≠ 0 by norm_num)
  rw [mul_sum,sum_filter]
  simp_rw [show ∀ a : α, ∀ x y : R, _ from fun a x y => selector (ternary a i) (ternary b i) x y]
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,← mul_sum,h0,h1,h2]
  simp

omit [CharZero R] in
private theorem many {s : Finset α} {k : ℕ} (ne : s.Nonempty) (nz : ∀ a ∈ s, u a ≠ 0)
    (h : Vanishes σ u s k) : 1 < s.card := by
  by_contra! le
  have pos := card_pos.mpr ne
  obtain ⟨a,rfl⟩ := card_eq_one.mp (show s.card = 1 by omega)
  exact nz a (mem_singleton_self _) (by simpa using h [] (Nat.zero_le _))

private theorem small {s : Finset α} {k : ℕ} (h : s.card ≤ 2^(k+1))
    (inj : Set.InjOn σ (s : Set α)) (size : 1 < s.card) :
    ∃ i b, b ∈ s ∧ (s.filter (fun a => σ a i = σ b i)).card ≤ 2^k := by
  classical
  obtain ⟨b,hb,c,hc,ne⟩ := one_lt_card.mp size
  have diff : σ b ≠ σ c := fun e => ne (inj hb hc e)
  obtain ⟨i,hi⟩ := Function.ne_iff.mp diff
  let t := s.filter (fun a => σ a i = σ b i)
  let v := s.filter (fun a => σ a i = σ c i)
  have dis : Disjoint t v := by
    apply disjoint_left.mpr
    intro a ha hv
    exact hi ((mem_filter.mp ha).2.symm.trans (mem_filter.mp hv).2)
  have sub : t ∪ v ⊆ s := union_subset (filter_subset _ _) (filter_subset _ _)
  have bound := (card_le_card sub).trans h
  rw [card_union_of_disjoint dis,pow_succ] at bound
  by_cases l : t.card ≤ 2^k
  · exact ⟨i,b,hb,l⟩
  · have r : v.card ≤ 2^k := by omega
    exact ⟨i,c,hc,r⟩

include ternary in
private theorem impossible (k : ℕ) (s : Finset α) (card : s.card ≤ 2^k)
    (inj : Set.InjOn σ (s : Set α)) (ne : s.Nonempty) (nz : ∀ a ∈ s, u a ≠ 0)
    (h : Vanishes σ u s k) : False := by
  induction k generalizing s with
  | zero => exact (many σ u ne nz h).not_ge (by simpa using card)
  | succ k ih =>
    obtain ⟨i,b,hb,le⟩ := small σ card inj (many σ u ne nz h)
    exact ih _ le (inj.mono (Finset.coe_subset.mpr (filter_subset _ _)))
      ⟨b,mem_filter.mpr ⟨hb,rfl⟩⟩ (fun a ha => nz a (mem_filter.mp ha).1)
      (restrict σ ternary u h i b)

include ternary in
theorem separate_on {s : Finset α} {k : ℕ} (inj : Set.InjOn σ (s : Set α))
    (card : s.card ≤ 2^k) (h : Vanishes σ u s k) : ∀ a ∈ s, u a = 0 := by
  classical
  intro a ha
  by_contra nz
  let t := s.filter (fun b => u b ≠ 0)
  have sub : t ⊆ s := filter_subset _ _
  apply impossible σ ternary u k t ((card_le_card sub).trans card)
    (inj.mono (Finset.coe_subset.mpr sub)) ⟨a,mem_filter.mpr ⟨ha,nz⟩⟩
    (fun b hb => (mem_filter.mp hb).2)
  intro l hl
  refine (sum_subset sub ?_).trans (h l hl)
  intro b hb notin
  have e : u b = 0 := by
    by_contra ne
    exact notin (mem_filter.mpr ⟨hb,ne⟩)
  rw [e,zero_mul]

include ternary in
theorem separate [Fintype α] {k : ℕ} (inj : Function.Injective σ) (card : Fintype.card α ≤ 2^k)
    (v : α → R) (zero : ∀ l : List ι, l.length ≤ 2*k → ∑ a, v a * ((l.map (σ a)).prod : ℤ) = 0) :
    ∀ a, v a = 0 := by
  intro a
  exact separate_on σ ternary v (s:=univ) inj.injOn card zero a (mem_univ a)

include ternary in
theorem span [Fintype α] {k : ℕ} (inj : Function.Injective σ) (card : Fintype.card α ≤ 2^k) :
    Submodule.span R (Set.range (fun l : {l : List ι // l.length ≤ 2*k} =>
      fun a => (((l.val.map (σ a)).prod : ℤ) : R))) = ⊤ := by
  classical
  by_contra h
  obtain ⟨f,ne,contain⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.mpr h)
  let dir (a b : α) := if a = b then (1 : R) else 0
  let v (a : α) := f (dir a)
  have eval (y : α → R) : ∑ a, v a * y a = f y := by
    have decomp : ∑ a, y a • dir a = y := by
      funext b
      simp [dir]
    calc
      _ = f (∑ a, y a • dir a) := by
        rw [map_sum]
        exact sum_congr rfl fun a _ => by rw [map_smul,smul_eq_mul,mul_comm]
      _ = f y := congrArg f decomp
  have kill := separate σ ternary inj card v (by
    intro l hl
    rw [eval (fun a => (((l.map (σ a)).prod : ℤ) : R))]
    exact contain (Submodule.subset_span ⟨⟨l,hl⟩,rfl⟩))
  apply ne
  apply LinearMap.ext
  intro y
  rw [← eval y]
  simp [kill]

#print axioms span
#print axioms separate_on
#print axioms separate
end FiniteDrawing.FiniteZero.Features
