import SolverShellShiftExposure

noncomputable section
namespace FreeNet.Distributed.Twelve.Strip
open SaddlePolygon SaddleMount SaddleMount.GuardChord SaddleMount.DividerSingleton
open scoped Classical
set_option maxHeartbeats 350000

variable {J : Type} {r : ℝ} (D : Strip r J)

theorem ends_strict (j : J) : D.l j < D.b j := by
  unfold l b GuardChord.left GuardChord.right
  have := (D.band j).ordered
  exact add_lt_add_right (mul_lt_mul_of_pos_left (by linarith) (pow_pos D.small.pos 24)) _

theorem early_near (j : J) :
    |early r (D.site j) (D.band j).lo - D.site j| ≤ 5*r^24 := by
  have d := pow_pos D.small.pos 24
  have t := abs_le.mp (D.bands j).1
  rw [early,abs_le]
  constructor <;> linarith only [mul_le_mul_of_nonneg_left t.1 d.le,
    mul_le_mul_of_nonneg_left t.2 d.le,D.small.mono (i:=26) (j:=24) (by decide),
    pow_pos D.small.pos 26]

theorem late_near (j : J) :
    |late r (D.site j) (D.band j).lo - D.site j| ≤ 5*r^24 := by
  have d := pow_pos D.small.pos 24
  have t := abs_le.mp (D.bands j).1
  rw [late,abs_le]
  constructor <;> linarith only [mul_le_mul_of_nonneg_left t.1 d.le,
    mul_le_mul_of_nonneg_left t.2 d.le,D.small.mono (i:=26) (j:=24) (by decide),
    pow_pos D.small.pos 26]

def OnLine (j : J) (a b : ℝ) (p : Point) : Prop :=
  p = D.dot j a ∨ p = D.dot j b ∨ 0 < D.residual j p

theorem core_support {S : Finset J} (sub : S ⊆ D.active)
    {j : J} (hj : j ∈ D.active) {a b : ℝ} (same : j ∈ S → a = D.l j ∧ b = D.b j)
    {p : Point} (hp : p ∈ D.core S) : D.OnLine j a b p := by
  simp only [core,Finset.mem_insert,Finset.mem_biUnion,pair,Finset.mem_singleton] at hp
  rcases hp with rfl|rfl|⟨k,hk,rfl|rfl⟩
  · exact .inr (.inr (D.residual_joint hj (by norm_num)))
  · exact .inr (.inr (D.residual_joint hj (by norm_num)))
  · by_cases e : j = k
    · subst k
      exact .inl (congrArg (D.dot j) (same hk).1.symm)
    exact .inr (.inr (D.residual_other hj (sub hk) e (D.in_range le_rfl (D.ends_ordered k))))
  · by_cases e : j = k
    · subst k
      exact .inr (.inl (congrArg (D.dot j) (same hk).2.symm))
    exact .inr (.inr (D.residual_other hj (sub hk) e (D.in_range (D.ends_ordered k) le_rfl)))

theorem sampled_support {j : J} (hj : j ∈ D.active) :
    ∃ a b : ℝ, a < b ∧ ∀ p ∈ D.samples, D.OnLine j a b p := by
  rcases le_or_gt D.active.card 5 with h|h
  · rw [D.samples_small h]
    exact ⟨_,_,D.ends_strict j,fun _ => D.core_support
      (Finset.Subset.refl _) hj (fun _ => ⟨rfl,rfl⟩)⟩
  obtain ⟨X⟩ := D.ends_exist h
  have k := (Finset.mem_filter.mp X.low).1
  have m := (Finset.mem_filter.mp X.high).1
  have ne : X.first ≠ X.last := by
    intro e
    have g := X.gap
    rw [e] at g
    linarith
  let S := (D.active.erase X.first).erase X.last
  have sub : S ⊆ D.active := (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
  rw [D.samples_big h X,shortened]
  by_cases u : j = X.first
  · subst j
    let a := early r (D.site X.first) (D.band X.first).lo
    refine ⟨a,a+1,by linarith,fun p hp => ?_⟩
    simp only [Finset.mem_insert] at hp
    rcases hp with rfl|rfl|w
    · exact .inl rfl
    · exact .inr (.inr (D.residual_other k m ne (D.late_near _)))
    exact D.core_support sub k (by simp [S]) w
  by_cases v : j = X.last
  · subst j
    let a := late r (D.site X.last) (D.band X.last).lo
    refine ⟨a,a+1,by linarith,fun p hp => ?_⟩
    simp only [Finset.mem_insert] at hp
    rcases hp with rfl|rfl|w
    · exact .inr (.inr (D.residual_other m k ne.symm (D.early_near _)))
    · exact .inl rfl
    exact D.core_support sub m (by simp [S]) w
  refine ⟨_,_,D.ends_strict j,fun p hp => ?_⟩
  simp only [Finset.mem_insert] at hp
  rcases hp with rfl|rfl|w
  · exact .inr (.inr (D.residual_other hj k u (D.early_near _)))
  · exact .inr (.inr (D.residual_other hj m v (D.late_near _)))
  exact D.core_support sub hj (fun _ => ⟨rfl,rfl⟩) w

#print axioms sampled_support
end FreeNet.Distributed.Twelve.Strip
