import Active

namespace FreeNet
noncomputable section
open SaddleKin
variable {E V : Type} [Fintype E] [Fintype V]

theorem sweep_cross (G : Network E V) (j₀ : V) (t : ℝ) :
    asSpin (sweep t) ∈ (rig E V).disjointPlates G j₀ := by
  refine ⟨fun i => circle _ _, ?_⟩
  intro l k y z u w hl hr
  change moved (asSpin (sweep t)) (.inl l) y z ≠ moved (asSpin (sweep t)) (.inr k) u w
  rw [placement,placement]
  have al := as_panel (i := .inl l) (G := G) (j₀ := j₀) (y := y) (z := z) hl
  have ar := as_panel (i := .inr k) (G := G) (j₀ := j₀) (y := u) (z := w) hr
  have ⟨il,lim⟩ := range (V := V) (.inl l)
  have ⟨ik,kim⟩ := range (E := E) (.inr k)
  have ⟨l₀,l₁⟩ := limits t (V := V) (.inl l)
  have ⟨k₀,k₁⟩ := limits t (E := E) (.inr k)
  rcases once t (rank_diff l k) with done | park
  · rw [done]
    exact Side.right_release (sc E V) il lim ik kim al ar k₀ k₁
  · rw [park]
    have ext := (SaddleMount.plate_extent (rig E V) G j₀ l k hl hr).1
    have gap := Bridge.left_release (fstBand (G.rect j₀ l k)) (sndBand (G.rect j₀ l k))
      (G.rect j₀ l k).isSome (tiny E V) il ik lim kim (rect_bands G j₀ l k).2.2
      y z u w _ l₀ l₁ al ar ext
    intro eq
    apply gap

    have h := (tiny E V).pos
    have near {a b : SaddleKin.V} (e : a = b) :
        |a.x-b.x| ≤ (rho E V)^47 ∧ |a.y-b.y| ≤ (rho E V)^47 ∧
        |a.z-b.z| ≤ (rho E V)^47 := by
      subst b
      simp only [sub_self,abs_zero]
      exact ⟨(pow_pos h _).le,(pow_pos h _).le,(pow_pos h _).le⟩
    exact near eq

theorem sweep_order (t : ℝ) : OrderOK (sweep (E := E) (V := V) t) := by
  constructor
  · intro i
    have h := (tiny E V).pos
    exact ⟨by linarith [(limits t i).1,pow_pos h 10], (limits t i).2⟩
  · intro i j he lt
    rcases once t (rank_same he lt) with done | park
    · exact .inr done
    · rw [park]
      exact .inl (start_range i).2.2

theorem sweep_safe (G : Network E V) (j₀ : V) :
    JoinedIn (safeDisk G j₀) ((rig E V).angles Network.released) (asSpin flat) :=
  sweep_join _ (fun t => (sweep_order t).safe (sweep_cross G j₀ t))

theorem chart_order (a : State E V) (h : ∀ i, |signal a i| ≤ 5) : OrderOK (advance a) := by
  have small : ∀ i, 2 * |advance a i| ≤ (rho E V)^10 :=
    fun i => Side.chart_bound (sc E V) (h i)
  refine ⟨?_, fun _ j _ _ => .inl (small j)⟩
  intro i
  exact ⟨by linarith [small i,neg_le_abs (advance a i)],
    ((side i).interval (sc E V) (range i).1 (range i).2 (small i)).2.le⟩

theorem chart_safe (G : Network E V) (j₀ : V) (hs : ∀ j, (G.gate j).simple)
    {a : State E V} (h : a ∈ G.clear j₀) : (rig E V).angles a ∈ safeDisk G j₀ := by
  have ok := (rig E V).clear_angle G j₀ hs h
  rw [← start_angles] at ok ⊢
  exact (chart_order a (signal_all h.1.1 h.1.2.1 h.1.2.2)).safe ok

theorem flat_support (l : L E) (y z : ℝ) :
    Q (1/(rig E V).r^3) ((rig E V).r^10) ((rig E V).rotL (asSpin flat) l y z) = 0 := by
  change Q _ _ (moved (asSpin flat) (.inl l) y z) = 0
  rw [placement]
  let s := sc E V
  let d := rig E V
  let r := rho E V
  have h := (Side.left.plate s (num_range l).1 (range (V := V) (.inl l)).2).dpos.ne'
  have hp : leftPlane (num l) (2*r^20*num l) (r^10) (d.A l) (d.ptL l y z) := rfl
  have e := height_left h hp (1/r^3) (center (1/r) (1/r^40) (num l))
    (Side.left.flat s (num l))
  have hf : ratio (Side.left.Dvec s (num l)) (Side.left.tiltRate s (num l))
      (Side.left.flat s (num l)) = 0 := ends_flat (sq_leftD _ _) _
  exact e.trans ((congrArg (_ * ·) hf).trans (mul_zero _))

theorem flat_image (G : Network E V) (j₀ : V) (i : Pin E V)
    {y z : ℝ} (p : (y,z) ∈ onLeaf G j₀ i) :
    Q (1/(rho E V)^3) ((rho E V)^10) (moved (asSpin flat) i y z) = 0 := by
  rw [placement]
  exact ((side i).flat_location (sc E V) (range i).1 (range i).2 (as_panel p)).1

theorem disk_cores (G : Network E V) (j₀ : V) :
    safeDisk G j₀ ⊆ (rig E V).openCores G j₀ := by
  refine Set.Subset.trans ?_ ((rig E V).contains_cores G j₀)
  exact fun _ h => ⟨h.1,fun l k y z u w => h.2.2 (.inl l) (.inr k) y z u w (by simp)⟩

theorem active_iff (G : Network E V) (j₀ : V) (hs : ∀ j, (G.gate j).simple)
    (hp : G.protectedOR) {a : E → Bool} (ha : G.legal a) (S : Set (Angles E V))
    (lo : safeDisk G j₀ ⊆ S) (hi : S ⊆ (rig E V).openCores G j₀) :
    JoinedIn S ((rig E V).angles (G.start a)) (asSpin flat) ↔
      Relation.ReflTransGen (Flip G.legal) a (fun _ => true) := by
  constructor
  · exact fun p => (rig E V).flat_necessary G j₀ ha hs (flat_support (V := V) .s)
      (p.mono hi)
  · intro h
    apply JoinedIn.mono _ lo
    refine JoinedIn.trans ?_ (sweep_safe G j₀)
    apply ((G.enough j₀ hp ha h).map (rig E V).angles_cont.continuousOn).mono
    rintro _ ⟨z,hz,rfl⟩
    exact chart_safe G j₀ hs hz

theorem all_plates (G : Network E V) (j₀ : V) (hs : ∀ j, (G.gate j).simple)
    (hp : G.protectedOR) {a : E → Bool} (ha : G.legal a) :
    JoinedIn (safeDisk G j₀) ((rig E V).angles (G.start a)) (asSpin flat) ↔
      Relation.ReflTransGen (Flip G.legal) a (fun _ => true) :=
  active_iff G j₀ hs hp ha _ (Set.Subset.refl _) (disk_cores G j₀)

#print axioms FreeNet.flat_image
#print axioms FreeNet.active_iff
#print axioms FreeNet.all_plates
end
end FreeNet
