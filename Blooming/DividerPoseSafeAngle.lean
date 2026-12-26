import DividerPoseSafeFlight

noncomputable section
namespace FreeNet.Distributed.Twelve
open SaddleKin SaddleMount.DividerPose
open scoped Classical
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 512
variable {r D₀ : ℝ} {n : ℕ} {I : SingleCut.Instance n}
variable (Z : Scheme I) (S : Twelve.Scale I r D₀)
open Real
open SaddleShell (UnitRange)
open SaddleShell.DividerMotion (Active Initial)

namespace Front

theorem home_clear (I : SingleCut.Instance n) :
    home I ∈ clear (padded I) (selector I) (marked I) := by
  have ha : (padded I).legal (init I) :=
    (GuardPadding.legal_iff (ForkTransfer.G I) _ _ (init I)).mpr (ForkTransfer.ha I)
  exact core_clear (padded I) (selector I) (marked I)
    (GuardPadding.simple (ForkTransfer.G I) _ _ (ForkTransfer.hs I))
    ((padded I).ready_core ((padded I).initial ha))

theorem Sound.phase {d : Side} {R : Rail r} (H : Sound d R) {q : ℝ}
    (h : 2*|q| ≤ r^10 ∨ (2*|five r| ≤ r^10 ∧ five r ≤ q ∧ q ≤ flat d R)) :
    inclination d R q ∈ Set.Icc (4*π/9) π := by
  rcases h with v | ⟨v,lo,hi⟩
  · exact ⟨(H.initial v).1,by linarith [(H.initial v).2,pi_pos]⟩
  have M : Monotone (inclination d R) := angle_mono _ _
  exact ⟨(H.initial v).1.trans (M lo),(M hi).trans_eq H.flat_angle⟩

theorem phase_read {q : Blade I → ℝ} (h : Stage Z S q) (b : Blade I) :
    2*|q b| ≤ r^10 ∨ (2*|five r| ≤ r^10 ∧ five r ≤ q b ∧ q b ≤ finish Z S b) := by
  rcases h with ⟨p,h,rfl⟩|g
  · exact .inl (small_dial S.left.toSmall h b)
  exact .inr ⟨small_five S.left.toSmall,g.span b⟩
end Front

namespace Scheme

theorem active_angle {σ τ : ℝ} {q : Blade I → ℝ}
    (start : σ ∈ Set.Ioc (0:ℝ) (π/3)) (now : 0 ≤ τ ∧ τ ≤ σ) (h : Front.Stage Z S q)
    (i : Tile I) :
    Active (Z.angle S σ (Front.dial r (home I)) i) (Z.angle S τ q i) := by
  rcases i with p|l|k
  · exact SaddleShell.DividerMotion.divider start ⟨sub_le_sub_left now.2 _,sub_le_self _ now.1⟩
  · have H := Front.soundL Z S l
    exact SaddleShell.DividerMotion.blade
      (H.initial (Front.small_dial S.left.toSmall (Front.home_clear I) (.inl l)))
      (H.phase (Front.phase_read Z S h (.inl l)))
  · have H := Front.soundR Z S k
    exact SaddleShell.DividerMotion.blade
      (H.initial (Front.small_dial S.left.toSmall (Front.home_clear I) (.inr k)))
      (H.phase (Front.phase_read Z S h (.inr k)))

theorem cont_angle {σ : ℝ → ℝ} {q : ℝ → Blade I → ℝ}
    (c : Continuous σ) (h : Continuous q) (i : Tile I) :
    Continuous fun u => Z.angle S (σ u) (q u) i := by
  rcases i with p|l|k
  · exact continuous_const.sub c
  · have a : Continuous (fun u => q u (.inl l)) := (continuous_apply (.inl l : Blade I)).comp h
    exact (angle_continuous (Front.axis .left ((Z.board S).row l))
      (Front.rate .left ((Z.board S).row l))).comp a
  · have a : Continuous (fun u => q u (.inr k)) := (continuous_apply (.inr k : Blade I)).comp h
    exact (angle_continuous (Front.axis .right ((Z.board S).col k))
      (Front.rate .right ((Z.board S).col k))).comp a

theorem end_angle (i : Tile I) : Z.angle S 0 (Front.finish Z S) i = π := by
  rcases i with p|l|k
  · exact sub_zero _
  · exact (Front.soundL Z S l).flat_angle
  · exact (Front.soundR Z S k).flat_angle

structure Show where
  σ : ℝ → ℝ
  q : ℝ → Blade I → ℝ
  η : ℝ
  pos : 0 < η
  ht : ∀ u ∈ UnitRange, Z.Gap S η (bent I (σ u)) (q u)
  small : ∀ i, 60 * (Z.grade i : ℝ) * σ 0 ≤ 1
  smax : σ 0 ≤ 1
  span : ∀ u, 0 ≤ σ u ∧ σ u ≤ σ 0
  act : ∀ u ∈ UnitRange, ∀ i, Active (Z.angle S (σ 0) (q 0) i) (Z.angle S (σ u) (q u) i)
  cont : ∀ i, Continuous fun u => Z.angle S (σ u) (q u) i
  finish : ∀ i, Z.angle S (σ 1) (q 1) i = π
  flat : σ 1 = 0
  stop : q 1 = Front.finish Z S
  start : q 0 = Front.dial r (home I)
  sz : 0 < σ 0

#print axioms active_angle
theorem depth_bound (i : Tile I) : Z.grade i ≤ groups I+1 := by
  rcases i with p|b
  · exact (DividerTree.support_bound p).trans (Nat.le_succ _)
  exact Nat.succ_le_succ (DividerTree.support_bound (Z.D.mount b))

structure Launch where
  σ : ℝ
  η : ℝ
  pos : 0 < η
  sz : 0 < σ
  initial : ∀ i, Initial (Z.angle S σ (Front.dial r (home I)) i)
  inner : Z.Gap S η (bent I σ) (Front.dial r (home I))
  outer : Z.Gap S η (bent I 0) (Front.finish Z S)
  small : ∀ i, 60 * (Z.grade i : ℝ) * σ ≤ 1
  smax : σ ≤ 1
  path : I.canReverse → ∃ H : Z.Show S, H.σ 0 = σ ∧ H.η = η

theorem launch {ε : ℝ} (p : 0 < ε) : ∃ L : Z.Launch S, L.σ ≤ ε := by
  obtain ⟨R⟩ : Nonempty (Z.Route S (bent I)) := Angles.bending Z S direction
  let b : ℝ := 60*((groups I:ℝ)+1)
  have bp : 0 < b := by unfold b; positivity
  let σ := min (min (min (min R.η ε) (π/3)) 1) (1/b)
  have h := R.pos
  have s : 0 < σ := by unfold σ; positivity
  have c : σ ≤ R.η ∧ σ ≤ ε ∧ σ ≤ π/3 ∧ σ ≤ 1 ∧ σ ≤ 1/b := by
    simpa only [σ,le_min_iff,and_assoc] using (le_rfl : σ ≤ σ)
  have small (i : Tile I) : 60*(Z.grade i : ℝ)*σ ≤ 1 := by
    have gi : (Z.grade i : ℝ) ≤ (groups I:ℝ)+1 := by exact_mod_cast Z.depth_bound i
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left gi (by norm_num : (0:ℝ) ≤ 60)) s.le).trans
      ((le_div_iff₀ bp).mp c.2.2.2.2)
  have inc : σ ∈ Set.Ioc (0:ℝ) (π/3) := ⟨s,c.2.2.1⟩
  have initial (i : Tile I) := (Z.active_angle S inc ⟨s.le,le_rfl⟩ (Front.start_stage Z S) i).initial
  refine ⟨⟨σ,R.η,h,s,initial,R.gap σ (by rw [abs_of_pos s]; exact c.1) _ R.start,
    R.gap 0 (by rw [abs_zero]; exact h.le) _ R.stop,small,c.2.2.2.1,?_⟩,c.2.1⟩
  intro yes
  obtain ⟨F⟩ := R.flight yes s.le
  refine ⟨⟨F.turn,F.q,R.η,h,fun u _ => F.gap c.1 u,?_,?_,?_,?_,
    Z.cont_angle S F.cont_turn F.cont,?_,F.last,F.stop,F.start,?_⟩,F.first,rfl⟩
  · rw [F.first]; exact small
  · rw [F.first]; exact c.2.2.2.1
  · rw [F.first]; exact F.bound
  · intro u _ i
    rw [F.first,F.start]
    exact Z.active_angle S inc (F.bound u) (F.stage u) i
  · rw [F.last,F.stop]; exact Z.end_angle S
  · rw [F.first]; exact s

theorem perform (yes : I.canReverse) : Nonempty (Z.Show S) := by
  obtain ⟨L,_⟩ := Z.launch S zero_lt_one
  obtain ⟨H,_⟩ := L.path yes
  exact ⟨H⟩

#print axioms launch
#print axioms perform

end Scheme
end FreeNet.Distributed.Twelve
