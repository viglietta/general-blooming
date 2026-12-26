import SolverLevelSearch

namespace Bridge.Workspace.NearCut
open Complexity FiniteDrawing.FiniteZero Thom Sweep Set
open scoped Classical
noncomputable section

private theorem classicalDec {P Q : Prop} [Decidable P] (e : P ↔ Q) :
    decide P = @decide Q (Classical.propDecidable Q) := by simp [e]

def Clear (p : Poly) (a v : ℝ) :=
  (¬ ∃ u, p.eval u = 0 ∧ a < u ∧ u < v) ∧
  (¬ ∃ u, p.eval u = 0 ∧ v < u ∧ u < a)

theorem find {p : Poly} {l r a : ℝ} (nz : p ≠ 0)
    (hl : p.eval l = 0) (hr : p.eval r = 0) (lt : l < r) (side : a = l ∨ a = r) :
    ∃ v, (BandSample.refinePoly p).eval v = 0 ∧
      (l < v ∧ v < r) ∧ p.eval v ≠ 0 ∧ Clear p a v := by
  have fin := (Band.roots nz).1
  rcases side with left|right
  · subst l
    obtain ⟨z,⟨hz,az⟩,minz⟩ := (fin.inter_of_left (Ioi a)).isCompact.exists_isMinOn
      ⟨r,hr,lt⟩ continuousOn_id
    have zr : z ≤ r := minz (show r ∈ _ ∩ Ioi a from ⟨hr,lt⟩)
    obtain ⟨v,h,good,eq⟩ := BandSample.between nz hl hz az
    refine ⟨v,eq,⟨h.1,h.2.trans_le zr⟩,good,?_,?_⟩
    · rintro ⟨u,hu,au,uv⟩
      exact (uv.trans h.2).not_ge (minz (show u ∈ _ ∩ Ioi a from ⟨hu,au⟩))
    · rintro ⟨u,_,vu,ua⟩
      exact h.1.not_ge (vu.trans ua).le
  · subst r
    obtain ⟨z,⟨hz,za⟩,maxz⟩ := (fin.inter_of_left (Iio a)).isCompact.exists_isMaxOn
      ⟨l,hl,lt⟩ continuousOn_id
    have lz : l ≤ z := maxz (show l ∈ _ ∩ Iio a from ⟨hl,lt⟩)
    obtain ⟨v,h,good,eq⟩ := BandSample.between nz hz hr za
    refine ⟨v,eq,⟨lz.trans_lt h.1,h.2⟩,good,?_,?_⟩
    · rintro ⟨u,_,au,uv⟩
      exact h.2.not_ge (au.trans uv).le
    · rintro ⟨u,hu,vu,ua⟩
      exact (h.1.trans vu).not_ge (maxz (show u ∈ _ ∩ Iio a from ⟨hu,ua⟩))

variable {X : Type} {s : X → Word} {d : X → ℕ} {p : X → Poly} {a l r v : X → ℝ}

theorem has (P : RootList s p d) (A : LevelCode s a) :
    Space s (fun x => [decide ((p x).eval (a x) = 0)]) := by
  have z := A.coeff.read_root P.coeff A.degree P.degree A.bound P.bound A.nz A.slot
  apply (z.eq_bit (ExactInt.const _ 0)).change
  intro x
  simp only [List.cons.injEq,and_true]
  rw [Bool.eq_iff_iff,decide_eq_true_eq,decide_eq_true_eq,Rational.signed_zero,A.read]

theorem between (P : RootList s p d) (L : LevelCode s l) (R : LevelCode s r) :
    Space s (fun x => [decide (∃ y, (p x).eval y = 0 ∧ l x < y ∧ y < r x)]) := by
  apply P.search (f:=fun x y => l x < y ∧ y < r x)
  intro Y u x b ctx B _
  apply (((L.lift x ctx).lt B).andDecide (B.lt (R.lift x ctx))).change
  intro z
  simp only [List.cons.injEq,and_true]
  apply classicalDec
  rfl

theorem clear (P : RootList s p d) (A : LevelCode s a) (V : LevelCode s v) :
    Space s (fun x => [decide (Clear (p x) (a x) (v x))]) := by
  apply ((between P A V).notDecide.andDecide (between P V A).notDecide).change
  intro z
  simp only [List.cons.injEq,and_true]
  rw [Bool.eq_iff_iff,decide_eq_true_eq,decide_eq_true_eq,Clear]

theorem select (P : RootList s p d) (L : LevelCode s l) (R : LevelCode s r)
    (A : LevelCode s a) (hl : ∀ x, (p x).eval (l x) = 0) (hr : ∀ x, (p x).eval (r x) = 0)
    (lt : ∀ x, l x < r x) (side : ∀ x, a x = l x ∨ a x = r x) :
    ∃ v, Nonempty (LevelCode s v) ∧ ∀ x, v x ∈ Ioo (l x) (r x) ∧
      (p x).eval (v x) ≠ 0 ∧ Clear (p x) (a x) (v x) := by
  let F x t := (l x < t ∧ t < r x) ∧ (p x).eval t ≠ 0 ∧ Clear (p x) (a x) t
  have h : RootList s (fun x => BandSample.refinePoly (p x)) (fun x => 2*d x-1) :=
    ⟨BandSample.access P.coeff P.degree P.bound,
      ((Short.const s 2).mul P.degree).sub (Short.const s 1),
      fun x => BandSample.nonzero (P.nz x),fun x => BandSample.degree (P.bound x)⟩
  have check : RootTest s (fun x => BandSample.refinePoly (p x)) F := by
    intro Y u x t ctx T _
    have m := ((L.lift x ctx).lt T).andDecide (T.lt (R.lift x ctx))
    have n := (has (P.lift x ctx) T).notDecide
    have o := clear (P.lift x ctx) (A.lift x ctx) T
    apply (m.andDecide (n.andDecide o)).change
    intro y
    simp only [List.cons.injEq,and_true]
    apply classicalDec
    rfl
  obtain ⟨v,hv,spec⟩ := h.pick check (fun x => find (P.nz x) (hl x) (hr x) (lt x) (side x))
  exact ⟨v,hv,fun x => (spec x).2⟩

#print axioms select
end
end Bridge.Workspace.NearCut
