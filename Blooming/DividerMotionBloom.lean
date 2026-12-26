import DividerMotionBridge

noncomputable section
namespace SaddleShell.DividerMotion
open Set

variable {μ t u : ℝ} {A : Plate μ t}
namespace Plate

inductive Face (A : Plate μ t)
  | front
  | back
  | strip (k : A.Edge) (h : 0 < (A.K k).shift)

namespace Mark

def on (p : A.Mark) : A.Face → Prop
  | .front => p.mode = none ∧ p.pos.2.2 = 0
  | .back => p.mode = none ∧ p.pos.2.2 = 1
  | .strip k _ => OnSide A.K k p.pos.1 p.pos.2.1 p.pos.2.2 ∧
      ((A.fixed = some k ∧ p.mode = none) ∨ (A.fixed ≠ some k ∧ p.mode = some k))

theorem label (p : A.Mark) : ∃ l, p.on l := by
  have hm := p.mat
  cases h : p.mode <;> rw [h] at hm
  · rcases hm with ⟨_,h0|h1⟩|⟨j,hj,hs⟩
    · exact ⟨.front,h,h0⟩
    · exact ⟨.back,h,h1⟩
    · exact ⟨.strip j (A.legal _ hj).1,hs,.inl ⟨hj,h⟩⟩
  · rename_i j
    exact ⟨.strip j hm.2.1,hm.1,.inr ⟨hm.2.2,h⟩⟩

def held (p : A.Mark) := p.mode = none ∨ p.pos.2.2 = 0

theorem stationary (p : A.Mark) (h : p.held) (u : ℝ) : p.openAt u = p.openAt 1 := by
  rcases h with h|h
  · simp [openAt,localAt,h,Panel.trace]
  · cases he : p.mode <;> simp [openAt,localAt,he,Panel.trace,placed,pose,push,h]

theorem front_height {p : A.Mark} (h : p.on .front) : p.height = 0 := by
  simp [height,localAt,h.1,Panel.trace,placed,h.2]

theorem rear_height {p : A.Mark} (h : p.on .back) : p.height = t := by
  simp [height,localAt,h.1,Panel.trace,placed,h.2]

theorem strip_height {p : A.Mark} {k : A.Edge} (h : p.mode = some k) : p.height = 0 := by
  simp [height,localAt,h,Panel.trace,pose]

theorem same_label {p q : A.Mark} {l : A.Face} (hp : p.on l) (hq : q.on l) :
    p.mode = q.mode ∧ (p.rear = q.rear ∨ A.fixed ≠ none) := by
  have eq (h : p.height = q.height) : p.rear = q.rear := by simp [rear,h]
  cases l with
  | front => exact ⟨hp.1.trans hq.1.symm,.inl (eq ((front_height hp).trans (front_height hq).symm))⟩
  | back => exact ⟨hp.1.trans hq.1.symm,.inl (eq ((rear_height hp).trans (rear_height hq).symm))⟩
  | strip k _ =>
    rcases hp.2 with ⟨h,e⟩|⟨h,e⟩
    · have f := (hq.2.resolve_right (fun g => g.1 h)).2
      exact ⟨e.trans f.symm,.inr (by rw [h]; simp)⟩
    · have f := (hq.2.resolve_left (fun g => h g.1)).2
      exact ⟨e.trans f.symm,.inl (eq ((strip_height e).trans (strip_height f).symm))⟩
end Mark
end Plate

variable {ι : Type*} {T : Tree ι μ t} {i j : ι}
namespace Tree
variable (T : Tree ι μ t)
theorem carry_rigid {p q : (T.plate i).Mark} {l : (T.plate i).Face}
    (hp : p.on l) (hq : q.on l) (u : ℝ) :
    sqDist (T.carry u p) (T.carry u q) = sqDist (p.openAt 1) (q.openAt 1) := by
  obtain ⟨hm,hr|hr⟩ := Plate.Mark.same_label hp hq
  · exact T.rigid p q hm hr _
  have he : i = T.hub := by by_contra h; exact hr (T.noBridge i h)
  subst i
  rw [T.fixed_hub,T.fixed_hub]
  exact p.rigid q hm ⟨le_rfl,zero_le_one⟩

variable {T}
namespace Bridge
variable (D : Bridge T)

theorem release_rigid {p q : (T.plate i).Mark} {l : (T.plate i).Face}
    (hp : p.on l) (hq : q.on l) (u : ℝ) :
    sqDist (D.releaseAt p u) (D.releaseAt q u) = sqDist (p.openAt 1) (q.openAt 1) := by
  rw [← T.carry_rigid hp hq 1,← D.rigid,← D.rigid (T.carry 1 p) (T.carry 1 q)]
  simp only [releaseAt,Homeomorph.apply_symm_apply]
  change _ = sqDist (D.coord p) (D.coord q)
  have ht := (T.plate i).thick
  cases l with
  | front =>
    rw [Dock.fixed ((D.height p).trans (Plate.Mark.front_height hp)),
      Dock.fixed ((D.height q).trans (Plate.Mark.front_height hq))]
  | back =>
    exact Dock.rigid_rear D.positive ht ((D.height p).trans (Plate.Mark.rear_height hp))
      ((D.height q).trans (Plate.Mark.rear_height hq)) u
  | strip k _ =>
    rcases hp.2 with ⟨h,e⟩|⟨h,e⟩
    · have f := (hq.2.resolve_right (fun g => g.1 h)).2
      have he : i = T.hub := by
        by_contra hi
        rw [T.noBridge _ hi] at h
        contradiction
      subst i
      rw [D.fixed] at h
      have hk := Option.some.inj h
      subst k
      obtain ⟨hx,hv⟩ := D.bridge_coord p e hp.1
      obtain ⟨hy,hw⟩ := D.bridge_coord q f hq.1
      exact Dock.rigid_strip D.positive ht hp.1.1.1 hq.1.1.1 hx hv hy hw u
    · have f := (hq.2.resolve_left (fun g => h g.1)).2
      rw [Dock.fixed ((D.height p).trans (Plate.Mark.strip_height e)),
        Dock.fixed ((D.height q).trans (Plate.Mark.strip_height f))]

def net (p : (T.plate i).Mark) := D.releaseAt p 2

theorem net_exact (h0 : T.Safe 0) (h1 : T.Safe 1)
    (p : (T.plate i).Mark) (q : (T.plate j).Mark) :
    (D.frame (D.net p)).2.1 = 0 ∧
    (D.net p = D.net q ↔ p.openAt 0 = q.openAt 0) ∧
    (D.net p = D.net q → p.openAt 1 = q.openAt 1) := by
  have he : D.net p = D.net q ↔ p.openAt 0 = q.openAt 0 := by
    rw [net,net,D.contact h1 p q (show (2:ℝ) ∈ Icc (0:ℝ) 2 from ⟨by norm_num,le_rfl⟩)]
    constructor
    · intro e
      simpa only [T.start] using T.contact h1 p q e 0
    · intro e
      exact T.contact h0 p q (by simpa only [T.start] using e) _
  exact ⟨D.flat h1 p,he,fun e => T.opening h0 p q ⟨le_rfl,zero_lt_one⟩ (he.mp e) _⟩

def bloom (p : (T.plate i).Mark) (u : ℝ) : Point :=
  if u ≤ 1 then p.openAt (1-u)
  else if u ≤ 2 then T.carry (u-1) p else D.releaseAt p (u-2)

theorem continuous (h1 : T.Safe 1) (p : (T.plate i).Mark) : Continuous (D.bloom p) := by
  unfold bloom
  apply Continuous.if_le
  · exact p.cont.comp (continuous_const.sub continuous_id)
  · apply Continuous.if_le
    · exact (T.cont p).comp (continuous_id.sub continuous_const)
    · exact (D.cont p).comp (continuous_id.sub continuous_const)
    · exact continuous_id
    · exact continuous_const
    · intro v hv
      change v = 2 at hv
      rw [hv,show (2:ℝ)-1 = 1 by norm_num,sub_self,D.start h1]
  · exact continuous_id
  · exact continuous_const
  · intro v hv
    change v = 1 at hv
    rw [hv,ite_eq_left (by norm_num : (1:ℝ) ≤ 2),sub_self,T.start]

@[simp] theorem bloom_start (p : (T.plate i).Mark) :
    D.bloom p 0 = (T.plate i).E.f (placed t p.pos) := by simp [bloom,p.start]

@[simp] theorem bloom_finish (p : (T.plate i).Mark) : D.bloom p 4 = D.net p := by
  norm_num [bloom,net]

theorem bloom_rigid {p q : (T.plate i).Mark} {l : (T.plate i).Face}
    (hp : p.on l) (hq : q.on l) (hu : u ∈ Icc (0:ℝ) 4) :
    sqDist (D.bloom p u) (D.bloom q u) = sqDist (D.bloom p 0) (D.bloom q 0) := by
  rw [D.bloom_start,D.bloom_start,← p.start,← q.start]
  unfold bloom
  split
  · exact p.rigid q (Plate.Mark.same_label hp hq).1 ⟨by linarith,by linarith [hu.1]⟩
  split
  · exact T.carry_rigid hp hq _
  · exact D.release_rigid hp hq _

theorem bloom_contact (h : ∀ v ∈ UnitRange, T.Safe v)
    (p : (T.plate i).Mark) (q : (T.plate j).Mark) (hu : u ∈ Ioc (0:ℝ) 4) :
    D.bloom p u = D.bloom q u ↔ D.net p = D.net q := by
  have h0 := h 0 ⟨le_rfl,zero_le_one⟩
  have h1 := h 1 ⟨zero_le_one,le_rfl⟩
  rw [(D.net_exact h0 h1 p q).2.1]
  have he {w} (hw : T.Safe w) : T.carry w p = T.carry w q ↔ p.openAt 0 = q.openAt 0 := by
    constructor
    · intro e
      simpa only [T.start] using T.contact hw p q e 0
    · intro e
      exact T.contact h0 p q (by simpa only [T.start] using e) _
  unfold bloom
  split
  · rename_i hle
    exact ⟨fun e => T.opening h0 p q ⟨by linarith,by linarith [hu.1]⟩ e _,
      fun e => T.opening h0 p q ⟨le_rfl,zero_lt_one⟩ e _⟩
  split
  · exact he (h _ ⟨by linarith,by linarith⟩)
  · rw [D.contact h1 p q (show u-2 ∈ Icc (0:ℝ) 2 from
      ⟨by linarith,by linarith [hu.2]⟩)]
    exact he h1

theorem bloom_safe (h : ∀ v ∈ UnitRange, T.Safe v)
    (p : (T.plate i).Mark) (q : (T.plate j).Mark) (hu : u ∈ Icc (0:ℝ) 4)
    (he : D.bloom p u = D.bloom q u) : D.bloom p 0 = D.bloom q 0 := by
  rcases hu.1.eq_or_lt with e|e
  · rwa [← e] at he
  have h0 := h 0 ⟨le_rfl,zero_le_one⟩
  have h1 := h 1 ⟨zero_le_one,le_rfl⟩
  rw [D.bloom_start,D.bloom_start,← p.start,← q.start]
  exact (D.net_exact h0 h1 p q).2.2 ((D.bloom_contact h p q ⟨e,hu.2⟩).mp he)

theorem bloom_retains (h : ∀ v ∈ UnitRange, T.Safe v)
    (p : (T.plate i).Mark) (q : (T.plate j).Mark) (hp : p.held) (hq : q.held)
    (he : D.bloom p 0 = D.bloom q 0) (hu : u ∈ Icc (0:ℝ) 4) :
    D.bloom p u = D.bloom q u := by
  rcases hu.1.eq_or_lt with e|e
  · rwa [← e]
  have h0 := h 0 ⟨le_rfl,zero_le_one⟩
  have h1 := h 1 ⟨zero_le_one,le_rfl⟩
  rw [D.bloom_contact h p q ⟨e,hu.2⟩,(D.net_exact h0 h1 p q).2.1,
    p.stationary hp,q.stationary hq,p.start,q.start,← D.bloom_start,← D.bloom_start]
  exact he

end Bridge
end Tree
#print axioms Tree.Bridge.continuous
#print axioms Tree.Bridge.bloom_rigid
#print axioms Tree.Bridge.bloom_contact
#print axioms Tree.Bridge.bloom_safe
#print axioms Tree.Bridge.bloom_retains
end SaddleShell.DividerMotion
