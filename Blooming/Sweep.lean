import Rig

namespace FreeNet
noncomputable section
open SaddleKin
variable {E V : Type} [Fintype E] [Fintype V]

def beginTurn (E V : Type) [Fintype E] [Fintype V] :=
  chart (1/(rho E V)^3) ((rho E V)^24) 5

theorem start_range (i : Pin E V) :
    0 ≤ beginTurn E V ∧ beginTurn E V < flat i ∧ 2 * |beginTurn E V| ≤ (rho E V)^10 := by
  have h := Side.chart_bound (sc E V) (x := 5) (by norm_num)
  exact ⟨Bridge.from_five (tiny E V) le_rfl,
    ((side i).interval (sc E V) (range i).1 (range i).2 h).2,h⟩

def rank (i : Pin E V) : ℝ := match i with
  | .inl l => (rig E V).imax - num l
  | .inr k => (rig E V).imax + (rig E V).jmax - num k

theorem rank_bounds (i : Pin E V) :
    0 ≤ rank i ∧ rank i + 1 ≤ (rig E V).imax + (rig E V).jmax := by
  have left : 1 ≤ (rig E V).imax := le_trans ((rig E V).rows .s).1 ((rig E V).rows .s).2
  have right : 1 ≤ (rig E V).jmax := le_trans ((rig E V).cols .g).1 ((rig E V).cols .g).2
  rcases i with l|k
  · have h : 1 ≤ (num l : ℝ) ∧ (num l : ℝ) ≤ (rig E V).imax := (rig E V).rows l
    rw [rank]; constructor <;> linarith
  · have h : 1 ≤ (num k : ℝ) ∧ (num k : ℝ) ≤ (rig E V).jmax := (rig E V).cols k
    rw [rank]; constructor <;> linarith

theorem rank_same {i j : Pin E V} (he : side i = side j) (lt : ix j < ix i) :
    rank i + 1 ≤ rank j := by
  have h : (ix j : ℝ) + 1 ≤ ix i := by exact_mod_cast lt
  cases i <;> cases j <;> simp only [side,ix,rank] at he h ⊢ <;> first | contradiction | linarith

theorem rank_diff (l : L E) (k : R V) :
    rank (V := V) (.inl l) + 1 ≤ rank (E := E) (.inr k) := by
  have h : (num k : ℝ) ≤ (rig E V).jmax := ((rig E V).cols k).2
  have u : 1 ≤ (num l : ℝ) := ((rig E V).rows l).1
  simp only [rank]
  linarith

def phase (t : ℝ) (i : Pin E V) :=
  max 0 (min 1 (t*((rig E V).imax + (rig E V).jmax) - rank i))
def sweep (t : ℝ) (i : Pin E V) := mix (beginTurn E V) (flat i) (phase t i)

theorem limits (t : ℝ) (i : Pin E V) : 0 ≤ sweep t i ∧ sweep t i ≤ flat i := by
  have u : phase t i ∈ Set.Icc (0:ℝ) 1 :=
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have h := between u (beginTurn E V) (flat i)
  have ⟨a,b,_⟩ := start_range i
  unfold sweep
  grind

theorem once (t : ℝ) {i j : Pin E V} (h : rank i + 1 ≤ rank j) :
    sweep t i = flat i ∨ sweep t j = beginTurn E V := by
  let z := t*((rig E V).imax + (rig E V).jmax)
  by_cases k : 1 ≤ z - rank i
  · have h₁ : phase t i = 1 := by
      change max 0 (min 1 (z - rank i)) = 1
      rw [min_eq_left k,max_eq_right zero_le_one]
    left; simp [sweep,h₁,mix]
  · have h₀ : phase t j = 0 := by
      change max 0 (min 1 (z - rank j)) = 0
      exact max_eq_left (min_le_of_right_le (by linarith))
    right; simp [sweep,h₀,mix]

theorem sweep_join (S : Set (Angles E V))
    (ok : ∀ t, asSpin (sweep t) ∈ S) :
    JoinedIn S ((rig E V).angles Network.released) (asSpin flat) := by
  rw [← start_angles]
  apply JoinedIn.ofLine (f := fun t => asSpin (sweep t))
  · apply (spin_cont.comp _).continuousOn
    unfold sweep phase mix
    fun_prop
  · apply congrArg asSpin
    funext i
    have h : phase 0 i = 0 := by
      simp only [phase,zero_mul]
      exact max_eq_left (min_le_of_right_le (by linarith [(rank_bounds i).1]))
    rw [sweep,h]
    simp only [mix,sub_zero,one_mul,zero_mul,add_zero]
    suffices signal (Network.released (E := E) (V := V)) i = 5 by rw [advance,this]; rfl
    rcases i with l|k
    · cases l <;> rfl
    · cases k <;> rfl
  · apply congrArg asSpin
    funext i
    have h : phase 1 i = 1 := by
      simp only [phase,one_mul]
      rw [min_eq_left (by linarith [(rank_bounds i).2]),max_eq_right zero_le_one]
    simp [sweep,h,mix]
  · rintro _ ⟨t,_,rfl⟩; exact ok t

end
end FreeNet
