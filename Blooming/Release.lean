import Robust
import Escape

namespace FreeNet
noncomputable section
open Aux
variable {E V : Type}

def ramp (k t : ℝ) := max 0 (min 1 (5*t-k))

theorem ramp_range (k t : ℝ) : ramp k t ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

theorem ramp_prev (k t : ℝ) : ramp (k+1) t = 0 ∨ ramp k t = 1 := by
  unfold ramp
  rcases le_total (5*t-k) 1 with h|h
  · exact .inl (max_eq_left (min_le_of_right_le (by linarith)))
  · rw [min_eq_left h, max_eq_right zero_le_one]
    exact .inr rfl

theorem ramp_guard (k t : ℝ) : guarded (5*ramp (k+1) t) (5*ramp k t) := by
  obtain ⟨h,h'⟩ := ramp_range (k+1) t
  have := ramp_prev k t
  unfold guarded
  grind

def helpers (z : ℝ) : Aux → ℝ
  | g => 5*ramp 0 z
  | s | t => 5*ramp 1 z
  | p | q => 5*ramp 2 z
  | u | v | w => 5*ramp 3 z

def bridge (b : V → ℝ) (z : ℝ) : State E V :=
  ((fun _ => 2+3*ramp 3 z, fun j => mix (b j) 5 (ramp 4 z)), helpers z)

theorem schedule {b : V → ℝ} (hb : ∀ j, |b j| ≤ 2) (z : ℝ) :
    ordered (bridge (E := E) b z) := by
  have h1 := ramp_guard 0 z
  have h2 := ramp_guard 1 z
  have h3 := ramp_guard 2 z
  have h4 := ramp_prev 3 z
  have prev := ramp_prev 2 z
  norm_num at h1 h2 h3 h4 prev
  obtain ⟨h, h'⟩ := ramp_range 3 z
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    change guarded (2+3*ramp 3 z) (5*ramp 2 z)
    unfold guarded
    grind
  · rintro _ (rfl|rfl|rfl) <;> exact h3
  · rintro _ (rfl|rfl) <;> exact h1
  · rintro _ (rfl|rfl) <;> exact h2
  · intro j
    change guarded (mix (b j) 5 (ramp 4 z)) (5*ramp 3 z)
    have := between (ramp_range 4 z) (b j) 5
    have hj := abs_le.mp (hb j)
    unfold guarded
    rcases h4 with e|e
    · simp [e,mix]; grind
    · grind
  · obtain ⟨k, k'⟩ := ramp_range 0 z
    simp only [bridge, helpers]
    grind

theorem bridge_cont (b : V → ℝ) : Continuous (bridge (E := E) b) := by
  apply Continuous.prodMk
  · simp only [mix,ramp]
    fun_prop
  · apply continuous_pi
    intro k
    cases k <;> simp only [helpers, ramp] <;> fun_prop

namespace Network
variable (G : Network E V)

theorem open_path (j₀ : V) (goal : G.legal fun _ => true) :
    JoinedIn (G.clear j₀) (G.start fun _ => true) released := by
  let b := G.selectors fun _ => true
  have hb : ∀ j, |b j| ≤ 2 := fun j => (G.initial goal j).1
  apply JoinedIn.ofLine (bridge_cont b).continuousOn
  · simp only [bridge,start,posed,Prod.mk.injEq]
    refine ⟨⟨?_,?_⟩,?_⟩
    · funext i; norm_num [ramp,enc]
    · funext j; norm_num [ramp,mix,b]
    · funext k; cases k <;> norm_num [ramp,helpers]
  · simp only [bridge,released,Prod.mk.injEq]
    refine ⟨⟨?_,?_⟩,?_⟩
    · funext i; norm_num [ramp]
    · funext j; norm_num [ramp,mix]
    · funext k; cases k <;> norm_num [ramp,helpers]
  rintro _ ⟨z,_,rfl⟩
  apply G.clearance _ (schedule hb z)
  intro j
  have h4 := ramp_prev 3 z
  norm_num at h4
  rcases h4 with h4|h4
  · have eq : (bridge (E := E) b z).1.2 j = b j := by simp [bridge,h4,mix]
    rw [eq]
    apply Gate.mono (G.initial goal j).2
    intro i hi
    left
    have inward' : G.pos j i = true := hi.symm
    simp [score, inward',bridge, (ramp_range 3 z).1]
  · have all : ∀ i : E, (bridge (E := E) b z).1.1 i = 5 := by
      intro i
      norm_num [bridge, h4]
    cases G.gate j <;> simp [Gate.tests,all]

theorem enough (j₀ : V) (hp : G.protectedOR) {a : E → Bool} (ha : G.legal a)
    (h : Relation.ReflTransGen (Flip G.legal) a (fun _ => true)) :
    JoinedIn (G.clear j₀) (G.start a) released := by
  have goal : G.legal fun _ => true := by
    cases h with
    | refl => exact ha
    | tail _ e => exact e.2.1
  exact (G.internal j₀ hp ha h).trans (G.open_path j₀ goal)

theorem signal_iff [Finite E] [Finite V] (j₀ : V) (hp : G.protectedOR)
    {a : E → Bool} (ha : G.legal a) (S : Set (State E V))
    (lower : G.clear j₀ ⊆ S) (upper : ∀ r ∈ S, ClosedBox r → G.avoids j₀ r) :
    JoinedIn S (G.start a) released ↔
      Relation.ReflTransGen (Flip G.legal) a (fun _ => true) :=
  ⟨fun h => G.necessity (j₀ := j₀) ha (h.mono (fun _ hr => upper _ hr)),
   fun h => (G.enough j₀ hp ha h).mono lower⟩

end Network
end
end FreeNet
