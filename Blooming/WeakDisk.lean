import RigidDisk

namespace FreeNet
noncomputable section
open SaddleKin
variable {E V : Type} [Fintype E] [Fintype V] (G : Network E V) (j₀ : V)

def weakDisk : Set (Angles E V) := {b |
  (rig E V).circle b ∧
  (∀ i y z, (y,z) ∈ interior (onLeaf G j₀ i) →
    ¬ ((moved b i y z).x, (moved b i y z).y) ∈ interior (root E V) ∨
    Q (1/(rho E V)^3) ((rho E V)^10) (moved b i y z) ≠ 0) ∧
  (∀ i j y z u w, i ≠ j → (y,z) ∈ interior (onLeaf G j₀ i) →
    (u,w) ∈ interior (onLeaf G j₀ j) → moved b i y z ≠ moved b j u w)}

theorem height_slope (i : Pin E V) (y z t : ℝ) :
    let M := 1/(rho E V)^3
    let K := (rho E V)^10
    Q M K (original i y (z+t)) =
      Q M K (original i y z) - t*D (2*(rho E V)^20*ix i) K := by
  cases i <;> simp only [original,Layout.ptL,Layout.ptR,Q,D,ix] <;>
    unfold rig rho <;> simp only [paper] <;> ring

theorem off_hinge (i : Pin E V) {y z : ℝ} (h : (y,z) ∈ interior (onLeaf G j₀ i)) :
    0 < Q (1/(rho E V)^3) ((rho E V)^10) (original i y z) := by
  obtain ⟨ε,he,sub⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h)
  have at' : (y,z+ε/2) ∈ onLeaf G j₀ i := by
    apply sub
    rw [Metric.mem_ball,Prod.dist_eq,max_lt_iff,dist_self,Real.dist_eq,
        add_sub_cancel_left,abs_of_pos (half_pos he)]
    exact ⟨he,by linarith⟩
  have hq := ((side i).panel_depth (sc E V) (as_panel at')).1
  change 0 ≤ Q (1/(rho E V)^3) ((rho E V)^10) (original i y (z+ε/2)) at hq
  rw [height_slope] at hq
  have pos := ((side i).plate (sc E V) (range i).1 (range i).2).dpos
  exact lt_of_lt_of_le (mul_pos (half_pos he) pos) (sub_nonneg.mp hq)

theorem strict_weak : strictDisk G j₀ ⊆ weakDisk G j₀ := by
  intro b h
  refine ⟨h.1,?_,fun i j y z u w ne hi hj =>
    h.2.2 i j y z u w ne (interior_subset hi) (interior_subset hj)⟩
  intro i y z hp
  by_contra! fail
  obtain ⟨t,_,e⟩ := h.2.1 i y z (interior_subset hp) ⟨interior_subset fail.1,fail.2⟩
  have q := off_hinge G j₀ i hp
  rw [e] at q
  exact q.ne' ((side i).hinge_q (sc E V) (ix i) t)

theorem lower_cont (p : SaddleMount.Pair) : Continuous p.lower := by
  unfold SaddleMount.Pair.lower SaddleMount.Pair.penalty SaddleMount.Band.dist
  cases p.tested <;> simp <;> fun_prop

theorem upper_cont (p : SaddleMount.Pair) : Continuous p.upper := by
  unfold SaddleMount.Pair.upper SaddleMount.Pair.penalty SaddleMount.Band.dist
  cases p.tested <;> simp <;> fun_prop

theorem inL (l : L E) {y z : ℝ}
    (h : ((rig E V).build G j₀).insideL l y z) : (y,z) ∈ interior (onLeaf G j₀ (.inl l)) := by
  exact SaddleMount.inside_plateL _ _ _ _ h

theorem inR (k : R V) {u w : ℝ}
    (h : ((rig E V).build G j₀).insideR k u w) : (u,w) ∈ interior (onLeaf G j₀ (.inr k)) := by
  exact SaddleMount.inside_plateR _ _ _ _ h

theorem weak_cores : weakDisk G j₀ ⊆ (rig E V).openCores G j₀ :=
  fun _ h => ⟨h.1, fun l k y z u w hl hk => h.2.2 (.inl l) (.inr k) y z u w
    (by simp) (inL G j₀ l hl) (inR G j₀ k hk)⟩

theorem weak_disk_iff (hs : ∀ j, (G.gate j).simple)
    (hp : G.protectedOR) {a : E → Bool} (ha : G.legal a) :
    JoinedIn (weakDisk G j₀) ((rig E V).angles (G.start a)) (asSpin flat) ↔
      Relation.ReflTransGen (Flip G.legal) a (fun _ => true) :=
  active_iff G j₀ hs hp ha _ ((strict_between G j₀).1.trans (strict_weak G j₀))
    (weak_cores G j₀)

#print axioms FreeNet.weak_disk_iff
end
end FreeNet
