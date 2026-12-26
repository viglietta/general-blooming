import SolverCandidateLabels

namespace FiniteDrawing.FiniteZero.Thom.Candidates
open Complexity Bridge.Workspace Bridge.Workspace.SignHash Finset
open scoped Classical
noncomputable section

variable {X : Type} {s : X → Word} {d w m i j : X → ℕ} {f : X → ℕ → ℝ}
    {c : ∀ x, Candidates (d x) (f x) (w x)}

structure Reader (s : X → Word) (c : ∀ x, Candidates (d x) (f x) (w x)) : Prop where
  degree : Short s d
  size : Short s w
  active : ∀ {Y : Type} {u : Y → Word} (x : Y → X) {i : Y → ℕ},
    Space u (fun y => s (x y)) → Short u i →
      Space u (fun y => [decide ((c (x y)).live (i y))])
  signs : ∀ {Y : Type} {u : Y → Word} (x : Y → X) {i j : Y → ℕ},
    Space u (fun y => s (x y)) → Short u i → Short u j → (∀ y, (c (x y)).live (i y)) →
      ExactInt u (fun y => signed (jet (d (x y)) (f (x y)) (j y) ((c (x y)).point (i y))))

namespace Reader

theorem lift (h : Reader s c) {Y : Type} {u : Y → Word} (x : Y → X)
    (ctx : Space u (fun y => s (x y))) :
    Reader (d:=d ∘ x) (f:=f ∘ x) (w:=w ∘ x) u (fun y => c (x y)) := by
  refine ⟨h.degree.lift x ctx,h.size.lift x ctx,?_,?_⟩
  · intro Z v y k sub hk
    exact h.active (x ∘ y) (ctx.lift y sub) hk
  · intro Z v y k l sub hk hl
    exact h.signs (x ∘ y) (ctx.lift y sub) hk hl

theorem actual (h : Reader s c) (hm : Short s m) (pos : ∀ x, 0 < m x)
    (hi : Short s i) (live : ∀ x, (c x).live (i x)) :
    ExactInt s (fun x => (label (d x) (f x) (m x) ((c x).point (i x)) : ℤ)) := by
  let a (x : X) (k : ℕ) := ((3^k % m x : ℕ) : ℤ) *
    (signed (jet (d x) (f x) (k+1) ((c x).point (i x))) + 1)
  have fast : IntFamily s a := by
    intro Y u x k ctx hk
    have pow := (Short.const u 3).powRem hk (hm.lift x ctx) (fun y => pos (x y))
    have sg := h.signs x ctx (hi.lift x ctx) hk.succ (fun y => live (x y))
    exact pow.exactInt.mul (sg.add (ExactInt.const u 1))
  apply (IntFamily.sum (f:=a) fast h.degree).change
  intro x
  rw [label_int,← Fin.sum_univ_eq_sum_range]

theorem hash (h : Reader s c) (hm : Short s m) (pos : ∀ x, 0 < m x)
    (hi : Short s i) : ExactInt s (fun x => (c x).code (m x) (i x)) := by
  let p (x : X) := (c x).live (i x)
  have ok := h.active id (Space.id s) hi
  have a := h.lift (@Subtype.val X p) (Space.id s |>.pull Subtype.val)
  have b := a.actual (hm.pull Subtype.val) (fun x => pos x.val)
    (hi.pull Subtype.val) (fun x => x.property)
  apply (ExactInt.whenTrue (p:=p) ok b).change
  intro x
  by_cases hp : p x <;> simp [code,p] at hp ⊢

theorem separate (h : Reader s c) (hm : Short s m) (pos : ∀ x, 0 < m x) :
    Space s (fun x => [decide (Good (d x) (f x) (m x))]) := by
  have hit : Space s (fun x => [decide (∃ i < w x, ∃ j < w x, (c x).clash (m x) i j)]) := by
    refine (h.size.exists_lt (fun x i => ∃ j < w x, (c x).clash (m x) i j) ?_).change ?_
    rotate_left
    · intro x; simp only [List.cons.injEq,and_true,decide_eq_decide]
    intro Y u x i ctx hi
    refine ((h.size.lift x ctx).exists_lt (fun y j => (c (x y)).clash (m (x y)) (i y) j) ?_).change ?_
    rotate_left
    · intro y; simp only [List.cons.injEq,and_true,decide_eq_decide]
    intro Z v y j sub hj
    have z := ctx.lift y sub
    have g := h.lift (x ∘ y) z
    have a := hi.lift y sub
    have t := hm.lift (x ∘ y) z
    have p := fun b => pos (x (y b))
    have same := (g.hash t p a).eq_bit (g.hash t p hj)
    apply ((h.active (x ∘ y) z a).andDecide ((h.active (x ∘ y) z hj).andDecide
      ((a.eq_bit hj).notDecide.andDecide same))).change
    intro b
    simp only [List.cons.injEq,and_true]
    rw [Bool.eq_iff_iff,decide_eq_true_eq,decide_eq_true_eq,clash]
    rfl
  apply hit.notDecide.change
  intro x
  simp only [List.cons.injEq,and_true]
  rw [Bool.eq_iff_iff,decide_eq_true_eq,decide_eq_true_eq,(c x).good_iff]

theorem canonical (h : Reader s c) : Short s (fun x => modulus (d x) (f x)) := by
  have lim := limit_space h.degree
  have acc : IntFamily s (fun x => mark (d x) (f x)) := by
    intro Y u x k ctx hk
    have check := (h.lift x ctx).separate ((lim.lift x ctx).sub hk).succ (fun _ => Nat.succ_pos _)
    apply (ExactInt.cond check (ExactInt.const u 1) (ExactInt.const u 0)).change
    intro y
    simp [mark]
  exact (lim.sub (IntFamily.last acc lim)).succ.change fun x => first_good (c x).nonzero

theorem test (h : Reader s c) (hj : Short s j) (hi : Short s i) :
    Space s (fun x => [decide ((c x).marked (j x) (i x))]) := by
  have same := (h.hash h.canonical (fun _ => modulus_pos _ _) hi).eq_bit hj.exactInt
  apply ((h.active id (Space.id s) hi).andDecide same).change
  intro x
  simp only [List.cons.injEq,and_true]
  rw [Bool.eq_iff_iff,decide_eq_true_eq,decide_eq_true_eq,marked,id_eq]

theorem active_label (h : Reader s c) (hj : Short s j) :
    Space s (fun x => [decide (occupied (d x) (f x) (modulus (d x) (f x)) (j x))]) := by
  have testAll := h.size.exists_lt (fun x i => (c x).marked (j x) i)
    (by
      intro Y u x i ctx hi
      exact (h.lift x ctx).test (hj.lift x ctx) hi)
  apply testAll.change
  intro x
  simp only [List.cons.injEq,and_true]
  rw [Bool.eq_iff_iff,decide_eq_true_eq,decide_eq_true_eq,(c x).exists_iff]

theorem index_space (h : Reader s c) (hj : Short s j) :
    Short s (fun x => (c x).index (j x)) := by
  apply IntFamily.last (d:=fun x => (c x).score (j x)) _ h.size
  intro Y u x i ctx hi
  have bit := (h.lift x ctx).test (hj.lift x ctx) hi
  apply (ExactInt.cond bit (ExactInt.const u 1) (ExactInt.const u 0)).change
  intro y
  simp [score]

end Reader

#print axioms Reader.index_space
#print axioms Reader.active_label
end
end FiniteDrawing.FiniteZero.Thom.Candidates
