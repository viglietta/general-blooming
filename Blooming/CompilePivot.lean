import CompileSweep
namespace FiniteDrawing.Compile
open Sweep Pivot
variable {m k n : ℕ} {V : Type}

theorem first (a b : Fin m → ℝ) (c d t : ℝ) (h : feasible a b t) (obj : c*t+d < 0) :
    ((∀ j, 0 ≤ a j) ∧ c < 0) ∨ ((∀ j, a j ≤ 0) ∧ 0 < c) ∨
    ((∀ j, 0 ≤ b j) ∧ d < 0) ∨
    ∃ i, a i ≠ 0 ∧ (∀ j, 0 ≤ update a b i (a j) (b j)) ∧ update a b i c d < 0 := by
  have pivot (i : Fin m) (hi : a i ≠ 0) (w : feasible a b (cut a b i))
      (o : c * cut a b i + d < 0) :
      ∃ i, a i ≠ 0 ∧ (∀ j, 0 ≤ update a b i (a j) (b j)) ∧ update a b i c d < 0 := by
    refine ⟨i,hi,fun j => ?_,?_⟩
    · rw [Pivot.scale _ _ _ hi]
      exact mul_nonneg (sq_nonneg _) (w j)
    rw [Pivot.scale _ _ _ hi]
    exact mul_neg_of_pos_of_neg (sq_pos_of_ne_zero hi) o
  by_cases l : ∃ i, 0 < a i
  · by_cases u : ∃ i, a i < 0
    · exact Or.inr (Or.inr (Or.inr ((Pivot.eliminate a b l u c d).mp ⟨t,h,obj⟩)))
    rcases lt_or_ge c 0 with hc | hc
    · exact Or.inl ⟨fun j => le_of_not_gt fun hj => u ⟨j,hj⟩,hc⟩
    obtain ⟨i,hi,ht,w⟩ := lower a b l h
    exact Or.inr (Or.inr (Or.inr (pivot i hi.ne' w (by
      linarith [mul_le_mul_of_nonneg_left ht hc]))))
  have hneg : ∀ i, a i ≤ 0 := fun j => le_of_not_gt fun hj => l ⟨j,hj⟩
  rcases lt_or_ge 0 c with hc | hc
  · exact Or.inr (Or.inl ⟨hneg,hc⟩)
  by_cases u : ∃ i, a i < 0
  · obtain ⟨i,hi,ht,w⟩ := upper a b u h
    exact Or.inr (Or.inr (Or.inr (pivot i hi.ne w (by
      linarith [mul_le_mul_of_nonpos_left ht hc]))))
  have hz : ∀ i, a i = 0 := fun i => le_antisymm (hneg i) (le_of_not_gt fun hi => u ⟨i,hi⟩)
  rcases lt_or_eq_of_le hc with hc | hc
  · exact Or.inl ⟨fun i => (hz i).ge,hc⟩
  exact Or.inr (Or.inr (Or.inl ⟨fun i => by simpa [hz] using h i,by simpa [hc] using obj⟩))

noncomputable def dot (p q : Env k) := ∑ i, p i * q i
theorem dot_cons (p : Env (k+1)) (t : ℝ) (w : Env k) :
    dot p (Fin.cons t w) = p 0 * t + dot (fun i => p i.succ) w := by
  simp [dot,Fin.sum_univ_succ]

theorem dot_update (a : ℝ) (v u w : Env k) (c : ℝ) :
    dot (fun j => a * (a * u j - v j * c)) w = a * (a * dot u w - dot v w * c) := by
  simp only [dot,Finset.mul_sum,Finset.sum_mul,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  ring

def hasSep (A : Fin m → Env k) (C : Env k) :=
  ∃ w : Env k, (∀ i, 0 ≤ dot (A i) w) ∧ dot C w < 0

theorem decompose (A : Fin m → Env (k+1)) (C : Env (k+1)) :
    hasSep A C ↔
    ((∀ i, 0 ≤ A i 0) ∧ C 0 < 0) ∨ ((∀ i, A i 0 ≤ 0) ∧ 0 < C 0) ∨
    hasSep (fun i (j : Fin k) => A i j.succ) (fun j => C j.succ) ∨
    ∃ i, A i 0 ≠ 0 ∧ hasSep
      (fun l (j : Fin k) => A i 0 * (A i 0 * A l j.succ - A i j.succ * A l 0))
      (fun j => A i 0 * (A i 0 * C j.succ - A i j.succ * C 0)) := by
  let a := fun i => A i 0
  let b := fun w : Env k => fun i => dot (fun j => A i j.succ) w
  let d := fun w : Env k => dot (fun j => C j.succ) w
  simp only [hasSep,dot_update]
  constructor
  · rintro ⟨w,h,o⟩
    obtain ⟨t,u,rfl⟩ : ∃ t, ∃ u : Env k, Fin.cons t u = w := ⟨w 0,Fin.tail w,by simp⟩
    simp only [dot_cons] at h o
    rcases first a (b u) (C 0) (d u) t h o with g|g|g|⟨i,e,hp⟩
    · exact Or.inl g
    · exact Or.inr (Or.inl g)
    · exact Or.inr (Or.inr (Or.inl ⟨u,g⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨i,e,u,hp⟩))
  rintro (⟨h,o⟩|⟨h,o⟩|⟨u,h,o⟩|⟨i,e,u,h,o⟩)
  · exact ⟨Fin.cons 1 (0 : Env k),by simpa [dot_cons,show ∀ p : Env k, dot p 0 = 0 by simp [dot]] using And.intro h o⟩
  · refine ⟨Fin.cons (-1) (0 : Env k),?_⟩
    simp [dot_cons,show ∀ p : Env k, dot p 0 = 0 by simp [dot],h,o]
  · exact ⟨Fin.cons 0 u,by simpa [dot_cons] using And.intro h o⟩
  refine ⟨Fin.cons (cut a (b u) i) u,?_⟩
  simp only [dot_cons]
  change ∀ j, 0 ≤ update a (b u) i (a j) (b u j) at h
  change update a (b u) i (C 0) (d u) < 0 at o
  have pos := sq_pos_of_ne_zero (show a i ≠ 0 from e)
  simp only [Pivot.scale a (b u) i e,mul_nonneg_iff_of_pos_left pos,← not_le] at h o
  exact ⟨h,lt_of_not_ge o⟩

def rowNext (a b c d : Poly V) := a.mul ((a.mul d).sub (b.mul c))
def goalNext (a b : Poly V) (c d : Line V n) :=
  Line.times a ((Line.times a d).sub (Line.times b c))

def search : (k : ℕ) → (Fin m → Fin k → Poly V) → (Fin k → Line V n) → Block V n
  | 0,_,_ => .bot
  | k+1,A,C =>
    let a := fun i => A i 0
    .either (.both (allFin m fun i => ge (.const (a i))) (lt (C 0)))
      (.either (.both (allFin m fun i => ge (.const (a i).opp)) (lt (C 0).opp))
        (.either (search k (fun i j => A i j.succ) (fun j => C j.succ))
          (any (List.finRange m) fun i =>
            .both (ne (.const (a i))) (search k
              (fun l j => rowNext (a i) (A i j.succ) (a l) (A l j.succ))
              (fun j => goalNext (a i) (A i j.succ) (C 0) (C j.succ))))))

theorem search_ok (z : V → ℝ) (w : Env n) (A : Fin m → Fin k → Poly V) (C : Fin k → Line V n) :
    holds (Line.ev z w) (search k A C) ↔
      hasSep (fun i j => Poly.ev z (A i j)) (fun j => Line.ev z w (C j)) := by
  induction k with
  | zero => simp [search,hasSep,dot]
  | succ k ih =>
    rw [search,decompose]
    simp [ih,rowNext,goalNext,Poly.ev]

#print axioms search_ok
end FiniteDrawing.Compile
