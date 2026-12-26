import SepDefs

noncomputable section
namespace SmallLock.Form
open SaddleShell SaddleShell.ActualFaces Set

set_option maxHeartbeats 500000

variable (f : Form) {A B : Set Point}

theorem eval_mix (x y : Point) (s : ℝ) :
    f.eval (mix3 x y s) = (1-s) * f.eval x + s * f.eval y := by
  simp only [mix3, eval]
  ring

theorem eval_add (x y : Point) {u v : ℝ} (h : u + v = 1) :
    f.eval (u • x + v • y) = u * f.eval x + v * f.eval y := by
  have e : u = 1-v := by linarith
  rw [e]
  exact f.eval_mix x y v

theorem support
    (h : ∀ x ∈ A, 0 ≤ f.eval x ∧ (f.eval x = 0 → x ∈ B)) :
    ∀ x ∈ convexHull ℝ A, 0 ≤ f.eval x ∧
      (f.eval x = 0 → x ∈ convexHull ℝ (A ∩ B)) := by
  let C := {x | 0 ≤ f.eval x ∧ (f.eval x = 0 → x ∈ convexHull ℝ (A ∩ B))}
  have ac : A ⊆ C :=
    fun x hx => ⟨(h x hx).1, fun hz => subset_convexHull ℝ _ ⟨hx, (h x hx).2 hz⟩⟩
  have cc : Convex ℝ C := by
    rintro x ⟨hx, cx⟩ y ⟨hy, cy⟩ u v hu hv e
    by_cases eu : u = 0
    · have ev : v = 1 := by linarith
      rw [eu, ev, zero_smul, zero_add, one_smul]
      exact ⟨hy, cy⟩
    by_cases ev : v = 0
    · have eu' : u = 1 := by linarith
      rw [ev, eu', zero_smul, add_zero, one_smul]
      exact ⟨hx, cx⟩
    have xu := mul_nonneg hu hx
    have yv := mul_nonneg hv hy
    constructor
    · rw [f.eval_add x y e]
      exact add_nonneg xu yv
    intro hz
    rw [f.eval_add x y e] at hz
    have zx := (mul_eq_zero.mp (show u * f.eval x = 0 by linarith)).resolve_left eu
    have zy := (mul_eq_zero.mp (show v * f.eval y = 0 by linarith)).resolve_left ev
    exact convex_convexHull ℝ _ (cx zx) (cy zy) hu hv e
  exact fun _ hx => convexHull_min ac cc hx

theorem negative (h : ∀ x ∈ A, f.eval x ≤ 0) :
    ∀ x ∈ convexHull ℝ A, f.eval x ≤ 0 := by
  have c : Convex ℝ {x | f.eval x ≤ 0} := by
    intro x hx y hy u v hu hv e
    change f.eval _ ≤ 0
    rw [f.eval_add x y e]
    exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos hu hx) (mul_nonpos_of_nonneg_of_nonpos hv hy)
  exact fun _ hx => convexHull_min (show A ⊆ {x | f.eval x ≤ 0} from fun x hx => h x hx) c hx

theorem cover
    (a : ∀ x ∈ A, 0 ≤ f.eval x ∧ (f.eval x = 0 → x ∈ B))
    (b : ∀ y ∈ B, f.eval y ≤ 0) :
    convexHull ℝ A ∩ convexHull ℝ B ⊆ convexHull ℝ (A ∩ B) := by
  intro x hx
  obtain ⟨lo, hit⟩ := f.support a x hx.1
  exact hit (le_antisymm (f.negative b x hx.2) lo)

theorem proper
    (a : ∀ x ∈ A, 0 ≤ f.eval x ∧ (f.eval x = 0 → x ∈ B))
    (b : ∀ y ∈ B, f.eval y ≤ 0)
    (w : ∃ x ∈ A, 0 < f.eval x) :
    ProperFace (convexHull ℝ A) (convexHull ℝ A ∩ convexHull ℝ B) := by
  refine ⟨⟨fun _ hx => hx.1, ?_⟩, (convex_convexHull ℝ _).inter (convex_convexHull ℝ _), ?_⟩
  · rintro h
    obtain ⟨x, hx, pos⟩ := w
    exact pos.not_ge (f.negative b x (h (subset_convexHull ℝ A hx)).2)
  intro x hx y hy s hs hm
  obtain ⟨lx, cx⟩ := f.support a x hx
  obtain ⟨ly, cy⟩ := f.support a y hy
  have ez : f.eval (mix3 x y s) = 0 :=
    le_antisymm (f.negative b _ hm.2) (f.support a _ hm.1).1
  rw [f.eval_mix] at ez
  obtain ⟨zx, zy⟩ := zero_mix lx ly hs ez
  have sub : convexHull ℝ (A ∩ B) ⊆ convexHull ℝ B :=
    convexHull_mono (inter_subset_right : A ∩ B ⊆ B)
  exact ⟨⟨hx, sub (cx zx)⟩, ⟨hy, sub (cy zy)⟩⟩

theorem corner {x : Point} (hx : x ∈ A) (z : f.eval x = 0)
    (strict : ∀ y ∈ A, y ≠ x → 0 < f.eval y) : IsCorner (convexHull ℝ A) x := by
  have h : ∀ y ∈ A, 0 ≤ f.eval y ∧ (f.eval y = 0 → y ∈ ({x} : Set Point)) := by
    intro y hy
    by_cases he : y = x
    · subst y
      exact ⟨z.ge, fun _ => rfl⟩
    · have pos := strict y hy he
      exact ⟨pos.le, fun eq => False.elim (pos.ne' eq)⟩
  have sub : convexHull ℝ (A ∩ {x}) ⊆ ({x} : Set Point) :=
    convexHull_min inter_subset_right (convex_singleton x)
  refine ⟨subset_convexHull ℝ _ hx, ?_⟩
  intro y hy p hp s hs hm
  obtain ⟨ly, cy⟩ := f.support h y hy
  obtain ⟨lp, cp⟩ := f.support h p hp
  have hz : (1-s) * f.eval y + s * f.eval p = 0 := by
    rw [← f.eval_mix, hm, z]
  obtain ⟨zy, zp⟩ := zero_mix ly lp hs hz
  exact ⟨sub (cy zy), sub (cp zp)⟩

end SmallLock.Form
end
