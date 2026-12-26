import DividerPoseSafeStage
import DividerExtent

noncomputable section
namespace FreeNet.Distributed.Twelve.Front
open SaddleKin SaddleMount
open scoped Classical
set_option maxHeartbeats 650000
set_option synthInstance.maxSize 512

variable {r D₀ q : ℝ} {n : ℕ} {I : SingleCut.Instance n}
variable {d : Side} {R : Rail r} {x : SaddlePolygon.Point}

variable (Z : Scheme I) (S : Twelve.Scale I r D₀)

theorem continuous_dial : Continuous (dial r (I:=I)) := by
  apply continuous_pi
  rintro (l|k)
  · cases l <;> simp only [dial,Sum.elim_inl,readL] <;> fun_prop
  · cases k <;> simp only [dial,Sum.elim_inr,readR] <;> fun_prop

theorem released : dial r (Network.released : Signals I) = fun _ => five r := by
  funext b
  rcases b with l|k
  · cases l <;> rfl
  · cases k <;> rfl

theorem chart_path (yes : I.canReverse) :
    JoinedIn {q | Stage Z S q} (dial r (home I)) (fun _ => five r) := by
  obtain ⟨p,h⟩ := clear_path yes
  exact ⟨⟨⟨fun t => dial r (p t),continuous_dial.comp p.continuous⟩,
    by simp,by simp [released]⟩,fun t => .inl ⟨p t,h t,rfl⟩⟩

def Far (r : ℝ) (v w : V) :=
  ¬ (|v.x-w.x| ≤ r^47 ∧ |v.y-w.y| ≤ r^47 ∧ |v.z-w.z| ≤ r^47)

theorem Far.ne {v w : V} (h : Far r v w) (pr : 0 < r) : v ≠ w := by
  rintro rfl
  exact h (by simp only [sub_self,abs_zero]; exact ⟨(pow_pos pr _).le,(pow_pos pr _).le,
    (pow_pos pr _).le⟩)

theorem model (l : Row I) (k : Col I) :
    let G := Z.board S
    (G.model l k).Design r ∧ |(Pair.axisL r (G.row l).A).sq| ≤ 3 ∧
    |(Pair.axisR r (G.col k).A).sq| ≤ 3 := by
  intro G
  exact Pair.mounted G.small (G.row l).row (G.col k).row
    (soundL Z S l).direction (abs_le.mp (G.row l).slope).2
    (soundR Z S k).direction (abs_le.mp (G.col k).slope).2 _ _ _

variable {l : Row I} {k : Col I} {p : Signals I} {y z u w : ℝ}

theorem chart_left (l : Row I) (k : Col I) (s t y z : ℝ) :
    let G := Z.board S
    let P := G.model l k
    let α := P.chart r (Pair.axisL r (G.row l).A).sq (Pair.axisR r (G.col k).A).sq s t
    move .left (G.row l) (r^27*s/2) (y,z) = (P.Lft α y z).spatial := by
  intro G P α
  unfold move rotate hinge
  rw [(soundL Z S l).base]
  exact Pair.leftTurn_eq (model Z S l k).1 (A:=(G.row l).A) rfl rfl _ s t y z

theorem chart_right (l : Row I) (k : Col I) (s t u w : ℝ) :
    let G := Z.board S
    let P := G.model l k
    let α := P.chart r (Pair.axisL r (G.row l).A).sq (Pair.axisR r (G.col k).A).sq s t
    move .right (G.col k) (r^27*t/2) (u,w) = (P.Rgt α u w).spatial := by
  intro G P α
  unfold move rotate hinge
  rw [(soundR Z S k).base]
  exact Pair.rightTurn_eq (model Z S l k).1 (B:=(G.col k).A) rfl rfl _ s t u w

theorem chart_clear (h : p ∈ clear (padded I) (selector I) (marked I))
    (hl : (y,z) ∈ blade Z S (.inl l)) (hr : (u,w) ∈ blade Z S (.inr k)) :
    Far r (put Z S (dial r p) (.inl l) (y,z)) (put Z S (dial r p) (.inr k) (u,w)) := by
  obtain ⟨E,ql,ql',qr,qr',guard⟩ := bounds Z S l k hl hr
  obtain ⟨D,hm,hn⟩ := model Z S l k
  obtain ⟨hs,ht⟩ := pair_bounds h.1.1 h.1.2.1 h.1.2.2 l k
  simp only [put,dial,Sum.elim_inl,Sum.elim_inr]
  rw [chart_left Z S l k _ (readR p k),chart_right Z S l k (readL p l)]
  intro bad
  by_cases g : Z.P.guard l k
  · exact (D.guard_chart_clear (guard g) ql ql' qr qr' hm hn hs ht)
      ⟨bad.1,bad.2.1,bad.2.2⟩
  refine (D.chart_clear E ql ql' qr qr' hm hn hs ht ?_) ⟨bad.1,bad.2.1,bad.2.2⟩
  change ((entry I l k).isSome || decide (Z.P.guard l k)) = true →
    1/2 ≤ max ((fstBand (entry I l k)).dist 1 (readL p l))
      ((sndBand (entry I l k)).dist 1 (readR p k))
  cases e : entry I l k with
  | none => simp [g]
  | some box =>
    intro _
    exact Distributed.margin _ _ _ h e

#print axioms chart_clear
#print axioms chart_path
end FreeNet.Distributed.Twelve.Front
