import AngleTrig

namespace FreeNet
noncomputable section
open SaddleKin Real Set
variable {E V : Type} [Fintype E] [Fintype V]

def incl (x : Pin E V → ℝ) (i : Pin E V) :=
  (side i).opening (sc E V) (ix i) (x i)

theorem continuous_incl : Continuous (incl (E := E) (V := V)) :=
  continuous_pi fun i => (angle_continuous _ _).comp (continuous_apply i)

theorem end_incl : incl (flat (E := E) (V := V)) = fun _ => π :=
  funext fun i => (side i).opening_flat (sc E V) (range i).1 (range i).2

theorem OrderOK.angle {x : Pin E V → ℝ} (h : OrderOK x) (i : Pin E V) :
    incl x i ∈ Icc (4*π/9) π := by
  have ⟨hl,hu⟩ := h.range' i
  have hn := (sc E V).kpos
  have low : 2*|(-(rho E V)^10/2)| ≤ (rho E V)^10 := by
    rw [abs_div,abs_neg,abs_of_pos hn,abs_of_pos (by norm_num : (0:ℝ)<2)]
    linarith
  have m : Monotone ((side i).opening (sc E V) (ix i)) := angle_mono _ _
  exact ⟨((side i).opening_small (sc E V) (range i).1 (range i).2 low).1.trans
      (m (show -(rho E V)^10/2 ≤ x i by linarith)),
    (m hu).trans_eq ((side i).opening_flat (sc E V) (range i).1 (range i).2)⟩

theorem chart_incl (G : Network E V) (j₀ : V) {a : State E V}
    (h : a ∈ G.clear j₀) (i : Pin E V) : incl (advance a) i ∈ Icc (4*π/9) (5*π/9) :=
  (side i).opening_small (sc E V) (range i).1 (range i).2
    (Side.chart_bound (sc E V) (signal_all h.1.1 h.1.2.1 h.1.2.2 i))

def corridor (G : Network E V) (j₀ : V) : Set (Pin E V → ℝ) :=
  {x | OrderOK x ∧ asSpin x ∈ spaced G j₀}

theorem continuous_advance : Continuous (advance (E := E) (V := V)) := by
  apply continuous_pi
  intro i
  exact (continuous_const.mul (signal_cont i)).div_const _

theorem sweep_corridor (G : Network E V) (j₀ : V) :
    JoinedIn (corridor G j₀) (advance Network.released) flat := by
  apply JoinedIn.ofLine (f := sweep)
  · apply Continuous.continuousOn
    unfold sweep phase mix
    fun_prop
  · funext i
    have h : phase 0 i = 0 := by
      simp only [phase,zero_mul]
      exact max_eq_left (min_le_of_right_le (by linarith [(rank_bounds i).1]))
    rw [sweep,h]
    simp only [mix,sub_zero,one_mul,zero_mul,add_zero]
    suffices signal (Network.released (E := E) (V := V)) i = 5 by rw [advance,this]; rfl
    rcases i with l|k
    · cases l <;> rfl
    · cases k <;> rfl
  · funext i
    have h : phase 1 i = 1 := by
      simp only [phase,one_mul]
      rw [min_eq_left (by linarith [(rank_bounds i).2]),max_eq_right zero_le_one]
    simp [sweep,h,mix]
  · rintro _ ⟨t,_,rfl⟩
    exact ⟨sweep_order t, (sweep_order t).spaced
      ((sweep_order t).safe (sweep_cross G j₀ t)) (final_gap G j₀ t)⟩

theorem corridor_iff (G : Network E V) (j₀ : V) (hs : ∀ j, (G.gate j).simple)
    (hp : G.protectedOR) {a : E → Bool} (ha : G.legal a) :
    JoinedIn (corridor G j₀) (advance (G.start a)) flat ↔
      Relation.ReflTransGen (Flip G.legal) a (fun _ => true) := by
  constructor
  · intro p
    apply (uniform_iff G j₀ hs hp ha).mp
    rw [← start_angles]
    apply (p.map spin_cont.continuousOn).mono
    rintro _ ⟨z,hz,rfl⟩
    exact hz.2
  · intro h
    refine JoinedIn.trans ?_ (sweep_corridor G j₀)
    apply ((G.enough j₀ hp ha h).map continuous_advance.continuousOn).mono
    rintro _ ⟨z,hz,rfl⟩
    refine ⟨chart_order z (signal_all hz.1.1 hz.1.2.1 hz.1.2.2),?_⟩
    rw [start_angles]
    exact chart_spaced G j₀ hs hz

#print axioms FreeNet.corridor_iff
end
end FreeNet
