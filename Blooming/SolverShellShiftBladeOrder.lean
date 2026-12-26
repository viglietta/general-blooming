import SolverShellShiftBladePick
import SolverShellShiftOrder

noncomputable section
namespace FreeNet.Distributed.Twelve.Strip
open SaddlePolygon
open scoped Classical
set_option maxHeartbeats 350000
variable {J : Type} {r : ℝ} (D : Strip r J) {j k : J} {b c : Bool}

theorem sample_near (j : J) (b : Bool) :
    |(D.sampleAt j b).1-D.site j| ≤ 5*r^24 := by
  unfold sampleAt
  split
  · cases b
    · exact D.early_near j
    · exact D.late_near j
  cases b
  · exact D.in_range le_rfl (D.ends_ordered j)
  · exact D.in_range (D.ends_ordered j) le_rfl

theorem sample_off (h : D.keep j b) {w : ℝ} (u : |w| ≤ 1/2) :
    D.sampleAt j b ≠ D.joint w := by
  have z : D.residual j (D.sampleAt j b) = 0 := by
    unfold sampleAt
    split <;> cases b <;> exact D.residual_on _ _
  intro e
  rw [e] at z
  exact (D.residual_joint h.1 u).ne' z

theorem sample_split (a : D.keep j false) (e : D.keep j true) :
    (D.sampleAt j false).1 < (D.sampleAt j true).1 := by
  rw [sampleAt,sampleAt,ite_eq_right (show ¬ D.compress j false from e.2),
    ite_eq_right (show ¬ D.compress j true from a.2)]
  exact D.ends_strict j

def ahead (j : J) (b : Bool) (k : J) (c : Bool) : Prop :=
  D.site j < D.site k ∨ (D.site j = D.site k ∧ b = false ∧ c = true)

theorem ahead_iff (a : D.keep j b) (e : D.keep k c) :
    D.ahead j b k c ↔ (D.sampleAt j b).1 < (D.sampleAt k c).1 := by
  rcases lt_trichotomy (D.site j) (D.site k) with t|t|t
  · exact iff_of_true (.inl t) (D.site_order t (D.sample_near j b) (D.sample_near k c))
  · obtain rfl := D.site_inj t
    cases b <;> cases c
    · simp [ahead]
    · exact iff_of_true (.inr ⟨rfl,rfl,rfl⟩) (D.sample_split a e)
    · exact iff_of_false (by simp [ahead]) (D.sample_split e a).not_gt
    · simp [ahead]
  exact iff_of_false (by simp [ahead,t.not_gt,t.ne'])
    (D.site_order t (D.sample_near k c) (D.sample_near j b)).not_gt

theorem sample_inj (a : D.keep j b) (e : D.keep k c) (p : D.sampleAt j b = D.sampleAt k c) :
    j = k ∧ b = c := by
  have u : ¬ D.ahead j b k c := fun h => ((D.ahead_iff a e).mp h).ne (congrArg Prod.fst p)
  have v : ¬ D.ahead k c j b := fun h => ((D.ahead_iff e a).mp h).ne (congrArg Prod.fst p.symm)
  have d : D.site j = D.site k := le_antisymm
    (le_of_not_gt (fun h => v (.inl h))) (le_of_not_gt (fun h => u (.inl h)))
  refine ⟨D.site_inj d,?_⟩
  cases b <;> cases c
  · rfl
  · exact (u (.inr ⟨d,rfl,rfl⟩)).elim
  · exact (v (.inr ⟨d.symm,rfl,rfl⟩)).elim
  · rfl

def precedes (j : J) (b : Bool) (k : J) (c : Bool) : Prop :=
  (D.s = 1 ∧ D.ahead j b k c) ∨ (D.s = -1 ∧ D.ahead k c j b)

theorem precedes_iff (a : D.keep j b) (e : D.keep k c) :
    D.precedes j b k c ↔ D.s * (D.sampleAt j b).1 < D.s * (D.sampleAt k c).1 := by
  unfold precedes
  rw [D.ahead_iff a e,D.ahead_iff e a]
  have t : (D.s-1)*(D.s+1) = 0 := by nlinarith [D.sign]
  rcases mul_eq_zero.mp t with z|z
  · rw [show D.s = 1 by linarith only [z]]
    norm_num
  rw [show D.s = -1 by linarith only [z]]
  norm_num

#print axioms sample_inj
#print axioms precedes_iff
end FreeNet.Distributed.Twelve.Strip
