import ShellSchedule

namespace SaddleShell.Dock
noncomputable section
open Set

variable {S t u p d x y z : ℝ} {P Q : Point}

def front (S t : ℝ) (P : Point) := P.2.1 = 0 ∧ P.1 < spanLen S t

def back (S t : ℝ) (P : Point) := P.2.1 = t ∧ P.1 ≤ S

def sloping (S t : ℝ) (P : Point) :=
  ∃ p ∈ Ioo (0:ℝ) 1, P.1 = p*S ∧ P.2.1 = p*t

def admissible (S t : ℝ) (P : Point) := front S t P ∨ back S t P ∨ sloping S t P

def last (S t : ℝ) (P : Point) (u : ℝ) : Point :=
  let h := if P.2.1 = 0 then (P.1,0) else if P.2.1 = t then rearPath S t (S-P.1) u
    else bridgePath S t (P.2.1/t) u
  (h.1,h.2,P.2.2)

theorem fixed (hv : P.2.1 = 0) (S t u : ℝ) : last S t P u = P := by
  simp only [last,hv,ite_true]
  exact Prod.ext rfl (Prod.ext hv.symm rfl)

theorem rear (ht : 0 < t) (hv : P.2.1 = t) (S u : ℝ) :
    last S t P u =
      ((rearPath S t (S-P.1) u).1,(rearPath S t (S-P.1) u).2,P.2.2) := by
  simp [last,hv,ht.ne']

theorem strip (ht : 0 < t) (hp : p ∈ UnitRange)
    (hx : P.1 = p*S) (hv : P.2.1 = p*t) (u : ℝ) :
    last S t P u = ((bridgePath S t p u).1,(bridgePath S t p u).2,P.2.2) := by
  rcases hp.1.eq_or_lt with he|h0
  · subst p
    simp [last,hx,hv,(attachments S t u).1]
  rcases hp.2.eq_or_lt with he|h1
  · subst p
    simp [last,hx,hv,ht.ne',(attachments S t u).2]
  have hn := (mul_pos h0 ht).ne'
  have hn' := (mul_lt_of_lt_one_left ht h1).ne
  simp [last,hv,hn,hn',mul_div_cancel_right₀ _ ht.ne']

theorem cont (hs : 0 < S) (t : ℝ) (P : Point) : Continuous (last S t P) := by
  have hr := (continuous_bridge hs t (P.2.1/t) (S-P.1)).1
  have hb := (continuous_bridge hs t (P.2.1/t) (S-P.1)).2
  unfold last
  by_cases h : P.2.1 = 0
  · simp only [h,ite_true]
    exact continuous_const
  · simp only [h,ite_false]
    by_cases h' : P.2.1 = t
    · simp only [h',ite_true]
      exact hr.fst.prodMk (hr.snd.prodMk continuous_const)
    · simp only [h',ite_false]
      exact hb.fst.prodMk (hb.snd.prodMk continuous_const)

theorem endpoints (ht : 0 < t) (h : admissible S t P) :
    last S t P 0 = P ∧ (last S t P 2).2.1 = 0 := by
  rcases h with h|h|⟨p,hp,hx,hv⟩
  · rw [fixed h.1,fixed h.1]; exact ⟨rfl,h.1⟩
  · rw [rear ht h.1,rear ht h.1,(bridge_ends S t 0 _).1,(bridge_ends S t 0 _).2.1]
    exact ⟨Prod.ext (by simp) (Prod.ext h.1.symm rfl),rfl⟩
  · have hp' : p ∈ UnitRange := ⟨hp.1.le,hp.2.le⟩
    rw [strip ht hp' hx hv,strip ht hp' hx hv,(bridge_ends S t p 0).2.2.1,
      (bridge_ends S t p 0).2.2.2]
    exact ⟨Prod.ext hx.symm (Prod.ext hv.symm rfl),rfl⟩

theorem rigid_rear (hs : 0 < S) (ht : 0 < t) (hp : P.2.1 = t) (hq : Q.2.1 = t) (u : ℝ) :
    sqDist (last S t P u) (last S t Q u) = sqDist P Q := by
  rw [rear ht hp,rear ht hq]
  have h := (rigid_bridge hs t 0 0 (S-P.1) (S-Q.1) u).1
  unfold dist2 at h
  simp only [sqDist,hp,hq]
  linarith

theorem rigid_strip {q : ℝ} (hs : 0 < S) (ht : 0 < t)
    (hp : p ∈ UnitRange) (hq : q ∈ UnitRange)
    (hx : P.1 = p*S) (hv : P.2.1 = p*t) (hy : Q.1 = q*S) (hw : Q.2.1 = q*t) (u : ℝ) :
    sqDist (last S t P u) (last S t Q u) = sqDist P Q := by
  rw [strip ht hp hx hv,strip ht hq hy hw]
  have h := (rigid_bridge hs t p q 0 0 u).2
  unfold dist2 at h
  have hL : (spanLen S t)^2 = S^2+t^2 := Real.sq_sqrt (by positivity)
  simp only [sqDist,hx,hy,hv,hw]
  linear_combination h + (p-q)^2 * hL

theorem sq_eq (h : sqDist P Q = 0) : P = Q := by
  unfold sqDist at h
  have h1 := sq_nonneg (P.1-Q.1)
  have h2 := sq_nonneg (P.2.1-Q.2.1)
  have h3 := sq_nonneg (P.2.2-Q.2.2)
  exact Prod.ext (by nlinarith) (Prod.ext (by nlinarith) (by nlinarith))

theorem front_back (hs : 0 < S) (ht : 0 < t) (hu : u ∈ Icc (0:ℝ) 2)
    (hp : front S t P) (hq : back S t Q) : last S t P u ≠ last S t Q u := by
  rw [fixed hp.1,rear ht hq.1]
  intro e
  have hxy := congrArg (fun R : Point => (R.1,R.2.1)) e.symm
  exact rear_clear hs ht hu (sub_nonneg.mpr hq.2) hp.2 (hxy.trans (Prod.ext rfl hp.1))

theorem strip_back (hs : 0 < S) (ht : 0 < t) (hu : u ∈ Icc (0:ℝ) 2)
    (hp : sloping S t P) (hq : back S t Q) : last S t P u ≠ last S t Q u := by
  obtain ⟨p,h,hx,hv⟩ := hp
  rw [strip ht ⟨h.1.le,h.2.le⟩ hx hv,rear ht hq.1]
  intro e
  exact h.2.ne ((bridge_rear_contact hs ht hu h.2.le (sub_nonneg.mpr hq.2)).mp
    (congrArg (fun R : Point => (R.1,R.2.1)) e)).1

theorem front_strip (hs : 0 < S) (ht : 0 < t) (hu : u ∈ Icc (0:ℝ) 2)
    (hp : front S t P) (hq : sloping S t Q)
    (hneq : P ≠ last S t Q 2) : last S t P u ≠ last S t Q u := by
  rw [fixed hp.1]
  rcases hu.2.eq_or_lt with he|h
  · rwa [he]
  obtain ⟨p,hp',hx,hv⟩ := hq
  rw [strip ht ⟨hp'.1.le,hp'.2.le⟩ hx hv]
  intro e
  have hh : P.2.1 = (bridgePath S t p u).2 := congrArg (fun R : Point => R.2.1) e
  exact (bridge_clear hs ht ⟨hu.1,h⟩ hp'.1).ne (hp.1.symm.trans hh)

theorem injective (hs : 0 < S) (ht : 0 < t) (hu : u ∈ Icc (0:ℝ) 2)
    (hp : admissible S t P) (hq : admissible S t Q)
    (h1 : front S t P → sloping S t Q → P ≠ last S t Q 2)
    (h2 : front S t Q → sloping S t P → Q ≠ last S t P 2)
    (h : last S t P u = last S t Q u) : P = Q := by
  have hr : sqDist (last S t P u) (last S t Q u) = 0 := by rw [h]; simp [sqDist]
  rcases hp with hp|hp|hp <;> rcases hq with hq|hq|hq
  · rwa [fixed hp.1,fixed hq.1] at h
  · exact (front_back hs ht hu hp hq h).elim
  · exact (front_strip hs ht hu hp hq (h1 hp hq) h).elim
  · exact (front_back hs ht hu hq hp h.symm).elim
  · exact sq_eq ((rigid_rear hs ht hp.1 hq.1 u).symm.trans hr)
  · exact (strip_back hs ht hu hq hp h.symm).elim
  · exact (front_strip hs ht hu hq hp (h2 hq hp) h.symm).elim
  · exact (strip_back hs ht hu hp hq h).elim
  · obtain ⟨p,hp,hx,hv⟩ := hp
    obtain ⟨q,hq,hy,hw⟩ := hq
    rw [rigid_strip hs ht ⟨hp.1.le,hp.2.le⟩ ⟨hq.1.le,hq.2.le⟩ hx hv hy hw] at hr
    exact sq_eq hr

end
end SaddleShell.Dock
