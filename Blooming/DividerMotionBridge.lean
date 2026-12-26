import DividerMotionHeight

noncomputable section
namespace SaddleShell.DividerMotion.Tree.Bridge
open Set

variable {μ t u : ℝ} {ι : Type*} {T : Tree ι μ t} {i j : ι}
variable (D : Bridge T)

theorem span_pos : 0 < spanLen D.line.shift t := by
  have hs := D.positive
  unfold spanLen
  positivity

theorem bound_front (p : (T.plate T.hub).Mark) (hf : p.height = 0) :
    (D.coord p).1 < spanLen D.line.shift t := by
  let A := T.plate T.hub
  have hm := p.mat
  have hh : 0 ≤ D.line.slack p.pos.1 p.pos.2.1 p.pos.2.2 := p.mem.2 D.edge
  rw [D.root_coord]
  unfold Plate.Mark.height Plate.Mark.localAt at hf
  unfold Plate.Mark.localAt
  cases he : p.mode <;> rw [he] at hm hf
  · have hp := (mul_eq_zero.mp (show p.pos.2.2*t = 0 from hf)).resolve_right A.thick.ne'
    rw [hp] at hh
    unfold Side.slack at hh
    simp only [bridgeCoordinates,Panel.trace,placed,excess]
    linarith [D.span_pos]
  · rename_i k
    have hn : D.edge ≠ k := by rintro rfl; exact hm.2.2 D.fixed
    have hdot := A.F.distinct_normals hn
    have hs : (A.K k).shift = D.line.shift := D.equal k hm.2.1
    have hd := gain_pos D.positive A.thick
      (show (0:ℝ) ∈ Ico (0:ℝ) 1 from ⟨le_rfl,zero_lt_one⟩)
    have hp : p.pos.2.2 ∈ UnitRange := p.mem.1
    have hx : 0 ≤ p.pos.2.2 * gain D.line.shift t 0 := mul_nonneg hp.1 hd.le
    simp only [bridgeCoordinates,Panel.trace,pose,excess_push]
    rw [hs,span_gain]
    have hlt := mul_lt_mul_of_pos_left hdot hd
    change gain D.line.shift t 0 * (D.line.a * (A.K k).a + D.line.b * (A.K k).b) <
      gain D.line.shift t 0 * 1 at hlt
    have hy := mul_le_mul_of_nonneg_left hlt.le hp.1
    unfold Side.slack at hh
    unfold excess
    rcases hp.2.eq_or_lt with e|h
    · rw [e] at hh
      rw [e]
      linarith
    · linarith [mul_lt_of_lt_one_left D.positive h,mul_le_of_le_one_left hd.le hp.2]

theorem bridge_coord (p : (T.plate T.hub).Mark) (he : p.mode = none)
    (hs : OnSide (T.plate T.hub).K D.edge p.pos.1 p.pos.2.1 p.pos.2.2) :
    (D.coord p).1 = p.pos.2.2*D.line.shift ∧ (D.coord p).2.1 = p.pos.2.2*t := by
  rw [D.root_coord]
  simp only [bridgeCoordinates,Plate.Mark.localAt,he,Panel.trace,placed]
  have hh : D.line.slack p.pos.1 p.pos.2.1 p.pos.2.2 = 0 := hs.2
  unfold Side.slack at hh
  exact ⟨by unfold excess; linarith,trivial⟩

theorem sloping_data (p : (T.plate i).Mark)
    (h : Dock.sloping D.line.shift t (D.coord p)) :
    ¬ p.ordinary ∧ i = T.hub := by
  obtain ⟨x,hx,_,hz⟩ := h
  rw [D.height] at hz
  have hn : ¬p.ordinary := by
    have ht := (T.plate i).thick
    rintro (h|h)
    · exact (mul_pos hx.1 ht).ne (h.symm.trans hz)
    · exact (mul_lt_of_lt_one_left ht hx.2).ne (hz.symm.trans h)
  exact ⟨hn,by by_contra hi; exact hn (T.ordinary p hi)⟩

theorem slope (p : (T.plate T.hub).Mark) (h : ¬ p.ordinary) :
    OnSide (T.plate T.hub).K D.edge p.pos.1 p.pos.2.1 p.pos.2.2 ∧
      p.mode = none ∧ p.pos.2.2 ∈ Ioo (0:ℝ) 1 := by
  obtain ⟨he,k,hk,hs,hp⟩ := p.sloping h
  rw [D.fixed] at hk
  rw [← Option.some.inj hk] at hs
  exact ⟨hs,he,hp⟩

theorem admissible (h : T.Safe 1) (p : (T.plate i).Mark) :
    Dock.admissible D.line.shift t (D.coord p) := by
  by_cases hi : i = T.hub
  · subst i
    by_cases ho : p.ordinary
    · rcases ho with hf|hr
      · exact .inl ⟨(D.height p).trans hf,D.bound_front p hf⟩
      refine .inr (.inl ⟨(D.height p).trans hr,?_⟩)
      have e : p.rear = true := decide_eq_true hr
      obtain ⟨he,hp⟩ := p.base e
      have hh : 0 ≤ D.line.slack p.pos.1 p.pos.2.1 p.pos.2.2 := p.mem.2 D.edge
      rw [hp] at hh
      unfold Side.slack at hh
      rw [D.root_coord]
      simp only [bridgeCoordinates,Plate.Mark.localAt,he,Panel.trace,placed,excess]
      linarith
    obtain ⟨hs,he,hp⟩ := D.slope p ho
    exact .inr (.inr ⟨_,hp,D.bridge_coord p he hs⟩)
  have hx := D.away h hi p
  rcases T.ordinary p hi with hf|hr
  · exact .inl ⟨(D.height p).trans hf,hx.trans D.span_pos⟩
  · exact .inr (.inl ⟨(D.height p).trans hr,hx.le.trans D.positive.le⟩)

theorem flat_bridge (q : (T.plate T.hub).Mark) (h : ¬q.ordinary) :
    Dock.last D.line.shift t (D.coord q) 2 =
      D.frame ((T.plate T.hub).E.f (pose D.line t 0 q.pos)) := by
  obtain ⟨hs,he,hp⟩ := D.slope q h
  obtain ⟨hx,hv⟩ := D.bridge_coord q he hs
  rw [Dock.strip (T.plate T.hub).thick ⟨hp.1.le,hp.2.le⟩ hx hv,
    (bridge_ends _ _ _ 0).2.2.2,D.root,D.root_coord,span_gain]
  have hh : D.line.slack q.pos.1 q.pos.2.1 q.pos.2.2 = 0 := hs.2
  unfold Side.slack at hh
  simp only [bridgeCoordinates,Plate.Mark.localAt,he,Panel.trace,placed,pose,push,
    excess,Prod.mk.injEq]
  refine ⟨?_,by ring,by ring⟩
  linear_combination hh - q.pos.2.2*gain D.line.shift t 0*D.line.unit

theorem front_clear (h : T.Safe 1) (p : (T.plate i).Mark) (q : (T.plate j).Mark)
    (hf : Dock.front D.line.shift t (D.coord p))
    (hb : Dock.sloping D.line.shift t (D.coord q)) :
    D.coord p ≠ Dock.last D.line.shift t (D.coord q) 2 := by
  obtain ⟨ho,hj⟩ := D.sloping_data q hb
  subst j
  obtain ⟨hs,he,hp⟩ := D.slope q ho
  have ht := (T.plate T.hub).thick
  by_cases hi : i = T.hub
  · subst i
    intro e
    rw [D.flat_bridge q ho,coord,T.fixed_hub] at e
    have heq := (T.plate T.hub).E.injective (D.frame.injective e)
    have hm := p.mat
    change p.localAt 0 = pose D.line t 0 q.pos at heq
    unfold Plate.Mark.localAt at heq
    cases ha : p.mode <;> rw [ha] at hm heq
    · have hz : p.height = 0 := (D.height p).symm.trans hf.1
      unfold Plate.Mark.height Plate.Mark.localAt at hz
      rw [ha] at hz
      have h0 := (mul_eq_zero.mp (show p.pos.2.2*t = 0 from hz)).resolve_right ht.ne'
      have hc : (p.pos.1,p.pos.2.1,p.pos.2.2) ∈ cell (T.plate T.hub).K := p.mem
      rw [h0] at hc
      change (p.pos.1,p.pos.2.1,p.pos.2.2*t) = _ at heq
      rw [h0,zero_mul] at heq
      exact hp.1.ne' ((pose_bases hs D.positive ht
        (show (0:ℝ) ∈ Ico (0:ℝ) 1 from ⟨le_rfl,zero_lt_one⟩)).2 hc heq.symm).1
    · rename_i k
      have hne : k ≠ D.edge := by rintro rfl; exact hm.2.2 D.fixed
      have hxy := congrArg (fun X : Point => (X.1,X.2.1)) heq
      exact hp.1.ne' ((T.plate T.hub).F.opening hne hm.1 hs hm.2.1 D.positive ht
        (show (0:ℝ) ∈ Ico (0:ℝ) 1 from ⟨le_rfl,zero_lt_one⟩) (.inl rfl) hxy).2.1
  obtain ⟨hx,hv⟩ := D.bridge_coord q he hs
  rw [Dock.strip ht ⟨hp.1.le,hp.2.le⟩ hx hv,(bridge_ends _ _ _ 0).2.2.2]
  intro e
  exact ((D.away h hi p).trans (mul_pos hp.1 D.span_pos)).ne (congrArg Prod.fst e)

def releaseAt (p : (T.plate i).Mark) (u : ℝ) :=
  D.frame.symm (Dock.last D.line.shift t (D.coord p) u)

theorem cont (p : (T.plate i).Mark) : Continuous (D.releaseAt p) :=
  D.frame.symm.continuous.comp (Dock.cont D.positive _ _)

theorem start (h : T.Safe 1) (p : (T.plate i).Mark) :
    D.releaseAt p 0 = T.carry 1 p := by
  rw [releaseAt,(Dock.endpoints (T.plate i).thick (D.admissible h p)).1,coord]
  simp

theorem flat (h : T.Safe 1) (p : (T.plate i).Mark) :
    (D.frame (D.releaseAt p 2)).2.1 = 0 := by
  rw [releaseAt,Homeomorph.apply_symm_apply]
  exact (Dock.endpoints (T.plate i).thick (D.admissible h p)).2

theorem contact (h : T.Safe 1) (p : (T.plate i).Mark) (q : (T.plate j).Mark)
    (hu : u ∈ Icc (0:ℝ) 2) :
    D.releaseAt p u = D.releaseAt q u ↔ T.carry 1 p = T.carry 1 q := by
  constructor
  · intro e
    exact D.frame.injective (Dock.injective D.positive (T.plate i).thick hu
      (D.admissible h p) (D.admissible h q) (D.front_clear h p q) (D.front_clear h q p)
      (D.frame.symm.injective e))
  · intro e
    simp only [releaseAt,coord,e]
#print axioms contact
#print axioms flat
end SaddleShell.DividerMotion.Tree.Bridge
