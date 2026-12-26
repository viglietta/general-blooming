import SolverSampleShellSlot

noncomputable section
namespace TriangleTree.Book.Jacket
open SaddleShell
open scoped Classical
set_option maxHeartbeats 400000

variable {ι κ : Type*} {L : ι → Side} {K : κ → Side}
  {μ t τ φ D : ℝ} {P Q : Point} {i j : ι} {k : κ} {I H : Side} {b : Bool}

open Set
variable {X : Type*} [TopologicalSpace X] {A : Set X}
    {f g : X → ℝ → Point} {l r : X → ℝ}

def Clearance (A : Set X) (f g : X → ℝ → Point) :=
  ∃ c > 0, ∀ x ∈ A, ∀ u ∈ Icc (0:ℝ) 1, c*u ≤ dist (f x u) (g x u)

theorem bounded_below {F : X → ℝ} (h : IsCompact A) (l : Continuous F)
    (p : ∀ x ∈ A, 0 < F x) : ∃ c > 0, ∀ x ∈ A, c ≤ F x := by
  by_cases w : A.Nonempty
  · obtain ⟨x,m,k⟩ := h.exists_isMinOn w l.continuousOn
    exact ⟨F x,p _ m,fun _ y => k y⟩
  exact ⟨1,one_pos,fun x a => (w ⟨x,a⟩).elim⟩

theorem compact_speed (h : IsCompact A)
    (a : Continuous (fun p : X × ℝ => f p.1 p.2))
    (b : Continuous (fun p : X × ℝ => g p.1 p.2))
    (c : Continuous l) (z : ∀ x ∈ A, 0 ≤ l x)
    (e : ∀ x ∈ A, l x = 0 → ∀ u ∈ Icc (0:ℝ) 1, f x u ≠ g x u)
    (d : ∀ x ∈ A, ∀ u ∈ Ioc (0:ℝ) 1, l x*u ≤ dist (f x u) (g x u)) :
    Clearance A f g := by
  let F (v : X × ℝ) := max (l v.1) (dist (f v.1 v.2) (g v.1 v.2))

  have p : ∀ v ∈ A ×ˢ Icc (0:ℝ) 1, 0 < F v := by
    rintro ⟨x,u⟩ ⟨m,k⟩
    rcases (z _ m).eq_or_lt with w|w
    · exact lt_of_lt_of_le (dist_pos.mpr (e _ m w.symm u k)) (le_max_right _ _)
    exact w.trans_le (le_max_left _ _)
  obtain ⟨s,pos,y⟩ := bounded_below (h.prod isCompact_Icc)
    ((c.comp continuous_fst).max (a.dist b)) p
  refine ⟨s,pos,?_⟩
  intro x m u k
  rcases k.1.eq_or_lt with w|w
  · rw [← w,mul_zero]
    exact dist_nonneg
  have j : s ≤ max (l x) (dist (f x u) (g x u)) := y (x,u) ⟨m,k⟩
  rcases le_max_iff.mp j with z'|z'
  · exact (mul_le_mul_of_nonneg_right z' k.1).trans (d _ m _ ⟨w,k.2⟩)
  exact (mul_le_of_le_one_right pos.le k.2).trans z'

theorem two_speeds (h : IsCompact A)
    (a : Continuous (fun p : X × ℝ => f p.1 p.2))
    (b : Continuous (fun p : X × ℝ => g p.1 p.2))
    (c : Continuous l) (k : Continuous r)
    (z : ∀ x ∈ A, 0 ≤ l x) (q : ∀ x ∈ A, 0 ≤ r x)
    (e : ∀ x ∈ A, l x = 0 → r x = 0 → ∀ u ∈ Icc (0:ℝ) 1, f x u ≠ g x u)
    (d : ∀ x ∈ A, ∀ u ∈ Ioc (0:ℝ) 1, l x*u ≤ dist (f x u) (g x u))
    (v : ∀ x ∈ A, ∀ u ∈ Ioc (0:ℝ) 1, r x*u ≤ dist (f x u) (g x u)) :
    Clearance A f g := by

  apply compact_speed h a b (c.max k) (fun _ m => (z _ m).trans (le_max_left _ _))
  · intro x m y
    apply e x m
    · exact le_antisymm ((le_max_left _ _).trans y.le) (z x m)
    exact le_antisymm ((le_max_right _ _).trans y.le) (q x m)
  intro x m u i
  rcases le_total (l x) (r x) with w|w
  · rw [max_eq_right w]; exact v x m u i
  rw [max_eq_left w]; exact d x m u i

#print axioms two_speeds
#print axioms compact_speed
end TriangleTree.Book.Jacket
