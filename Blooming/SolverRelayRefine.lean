import SolverRelayChain

namespace Bridge.Workspace.Relay
open Complexity FiniteDrawing.FiniteZero Thom Sweep Set
noncomputable section

theorem subdivide {S : Set ℝ} (finite : S.Finite) {l r : ℝ}
    (lt : l < r) (left : l ∈ S) (right : r ∈ S)
    (R : ℝ → ℝ → Prop) (trans : ∀ {u v w}, R u v → R v w → R u w)
    (atom : ∀ u v, l ≤ u → v ≤ r → u < v → u ∈ S → v ∈ S →
      (∀ t ∈ Ioo u v, t ∉ S) → R u v) : R l r := by
  let T := {u ∈ S | u ≤ r ∧ (u = l ∨ R l u) ∧ l ≤ u}
  have small : T.Finite := finite.subset (fun _ h => h.1)
  obtain ⟨u,hu,maximal⟩ := small.isCompact.exists_isMaxOn
    ⟨l,left,lt.le,Or.inl rfl,le_rfl⟩ continuousOn_id
  obtain ⟨us,ur,progress,lu⟩ := hu
  rcases ur.eq_or_lt with eq|next
  · subst u
    exact progress.resolve_left lt.ne'
  obtain ⟨v,hv,least⟩ := (finite.inter_of_left (Ioi u)).isCompact.exists_isMinOn
    ⟨r,right,next⟩ continuousOn_id
  have uv : u < v := hv.2
  have vr : v ≤ r := least (show r ∈ S ∩ Ioi u from ⟨right,next⟩)
  have edge := atom u v lu vr uv us hv.1 (by
    intro t ht hit
    exact ht.2.not_ge (least (show t ∈ S ∩ Ioi u from ⟨hit,ht.1⟩)))
  have reach : R l v := progress.elim (fun eq => eq ▸ edge) (fun p => trans p edge)
  exact (uv.not_ge (maximal (show v ∈ T from ⟨hv.1,vr,.inr reach,lu.trans uv.le⟩))).elim

variable {X : Type} {D : Data X} {d : Sweeps D} {a : Live D}

theorem refine_track {z : ℝ → SpaceAt a} {l r : ℝ} (lt : l < r)
    (left : (d a).q.eval l = 0) (right : (d a).q.eval r = 0)
    (c : ContinuousOn z (Icc l r)) (ok : ∀ t ∈ Ioo l r, covered d a z t) :
    cross d a (z l) (z r) := by
  apply subdivide (Band.roots (d a).atlas.nonzero).1 lt left right
    (fun u v => cross d a (z u) (z v)) cross_trans
  intro u v lu vr uv hu hv clear
  exact fine uv hu hv clear (c.mono (Icc_subset_Icc lu vr))
    (fun t ht => ok t (Ioo_subset_Ioo lu vr ht))

#print axioms refine_track
end
end Bridge.Workspace.Relay
