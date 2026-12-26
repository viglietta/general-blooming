import DividerMotionStrip

noncomputable section
namespace SaddleShell.DividerMotion
open Set
variable {μ t v u : ℝ} {A B : Plate μ t} {J : Joint} {L : List Joint}

structure Joint.Fit (J : Joint) (A B : Plate μ t) where
  parent : A.Edge
  child : B.Edge
  left : ∀ P, xy (J.frame (A.E.f P)) = sectionAt (A.K parent) P
  right : ∀ Q, xy (J.frame (B.E.f Q)) =
    inLeaf J.start (sectionAt (B.K child) Q).1 Q.2.2
  pShift : -(A.K parent).shift = inset J.start t t
  cShift : -(B.K child).shift = inset J.start t t
  pThin : A.Thin parent
  cThin : B.Thin child

namespace Joint.Fit
variable (F : J.Fit A B)

theorem closed {P Q : Point} (hp : P ∈ cell A.K) (hq : Q ∈ cell B.K)
    (h : A.E.f (placed t P) = B.E.f (placed t Q)) :
    OnSide A.K F.parent P.1 P.2.1 P.2.2 ∧ OnSide B.K F.child Q.1 Q.2.1 Q.2.2 ∧
      P.2.2 = Q.2.2 := by
  have he := congrArg (fun Z => xy (J.frame Z)) h
  rw [F.left,F.right] at he
  have hm : inLeaf J.start (-(B.K F.child).shift) t = (-(A.K F.parent).shift,t) := by
    rw [F.pShift,F.cShift]
    exact J.initial.miter t
  obtain ⟨_,_,h1,h2,h3⟩ := wedge_contact hm A.thick B.thick
    (fixed_wedge hp A.thick F.parent) (fixed_wedge hq B.thick F.child) he
  exact ⟨⟨hp,h1⟩,⟨hq,h2⟩,h3⟩

theorem opening (p : A.Mark) (q : B.Mark) (hv : v ∈ Ico (0:ℝ) 1)
    (h : p.openAt v = q.openAt v) :
    (∀ u, p.openAt u = q.openAt u) ∧
      OnSide A.K F.parent p.pos.1 p.pos.2.1 p.pos.2.2 ∧
      OnSide B.K F.child q.pos.1 q.pos.2.1 q.pos.2.2 ∧ p.pos.2.2 = q.pos.2.2 := by
  have he := congrArg (fun Z => xy (J.frame Z)) h
  unfold Plate.Mark.openAt at he
  rw [F.left,F.right] at he
  have hm : inLeaf J.start (-(B.K F.child).shift) t = (-(A.K F.parent).shift,t) := by
    rw [F.pShift,F.cShift]
    exact J.initial.miter t
  obtain ⟨ha,hb,h1,h2,h3⟩ := wedge_contact hm A.thick B.thick
    (Panel.trace_wedge p.mat A.thick hv F.parent F.pThin)
    (Panel.trace_wedge q.mat B.thick hv F.child F.cThin) he
  have hA := Panel.unchanged p.mat A.thick hv ha
  have hB := Panel.unchanged q.mat B.thick hv hb
  refine ⟨fun w => ?_,⟨p.mem,h1⟩,⟨q.mem,h2⟩,h3⟩
  unfold Plate.Mark.openAt Plate.Mark.localAt at h ⊢
  rw [hA,hB] at h ⊢
  exact h

theorem parent_ray (p : A.Mark) (hp : p.ordinary) :
    ∃ r : ℝ, 0 ≤ r ∧ xy (J.frame (p.openAt 0)) =
      parentPt (J.dx t p.rear) (dy t p.rear) r ∧
      (r = 0 → OnSide A.K F.parent p.pos.1 p.pos.2.1 p.pos.2.2 ∧
        (p.pos.2.2 = 0 ∨ p.pos.2.2 = 1)) := by
  obtain ⟨r,hr,he,hh⟩ := Plate.radial p hp F.pThin
  rw [F.pShift] at he
  exact ⟨r,hr,(F.left _).trans he,fun e => ⟨⟨p.mem,(hh e).1⟩,(hh e).2⟩⟩

theorem child_ray (q : B.Mark) (hq : q.ordinary) :
    ∃ s : ℝ, 0 ≤ s ∧ (∀ u, xy (J.frame (J.rotate t q.rear u (q.openAt 0))) =
      ray (J.dx t q.rear) (dy t q.rear) (J.angle u) s) ∧
      (s = 0 → (∀ u, J.rotate t q.rear u (q.openAt 0) = q.openAt 0) ∧
        OnSide B.K F.child q.pos.1 q.pos.2.1 q.pos.2.2 ∧
          (q.pos.2.2 = 0 ∨ q.pos.2.2 = 1)) := by
  obtain ⟨s,hs,he,hh⟩ := Plate.radial q hq F.cThin
  rw [F.cShift] at he
  have h1 : xy (J.frame (q.openAt 0)) =
      ray (J.dx t q.rear) (dy t q.rear) J.start s := by
    rw [Plate.Mark.openAt,F.right]
    change inLeaf _ _ (sectionAt (B.K F.child) (q.localAt 0)).2 = _
    rw [he]
    have hm := J.initial.miter t
    simp only [inLeaf,Prod.mk.injEq] at hm
    cases q.rear <;> simp [dx,dy,ray,inLeaf,Prod.mk.injEq]
    constructor <;> linarith [hm.1,hm.2]
  refine ⟨s,hs,J.ray_section t q.rear h1,fun e => ?_⟩
  rw [e] at h1
  exact ⟨J.centered t q.rear (by simpa [ray] using h1),
    ⟨q.mem,(hh e).1⟩,(hh e).2⟩

theorem active (p : A.Mark) (q : B.Mark) (hp : p.ordinary) (hq : q.ordinary)
    (ha : Active J.start (J.angle u)) (hL : Shallow L u)
    (h : run t p.rear u L (p.openAt 0) = run t q.rear u (J::L) (q.openAt 0)) :
    p.rear = q.rear ∧
    (∀ w, run t p.rear w L (p.openAt 0) = run t q.rear w (J::L) (q.openAt 0)) ∧
    OnSide A.K F.parent p.pos.1 p.pos.2.1 p.pos.2.2 ∧
    OnSide B.K F.child q.pos.1 q.pos.2.1 q.pos.2.2 ∧
    (p.pos.2.2 = 0 ∨ p.pos.2.2 = 1) ∧ p.pos.2.2 = q.pos.2.2 := by
  obtain ⟨r,hr,he,hh⟩ := F.parent_ray p hp
  obtain ⟨s,hs,hf,hk⟩ := F.child_ray q hq
  rw [run] at h
  have same : p.rear = q.rear := by
    have hq' := hf u
    cases a : p.rear <;> cases b : q.rear
    · rfl
    · rw [a] at he h
      rw [b] at hq' h
      have gap := opposite (a := false) (b := true) ha A.thick hs he hq'
      rw [J.rigid] at gap
      exact (hL.separated A.thick gap h).elim
    · rw [a] at he h
      rw [b] at hq' h
      have gap := opposite (a := true) (b := false) ha A.thick hr hq' he
      rw [J.rigid] at gap
      exact (hL.separated A.thick gap h.symm).elim
    · rfl
  rw [same] at h he
  have h0 := run_injective t q.rear u L h
  have h1 := (he.symm.trans (congrArg (fun Z => xy (J.frame Z)) h0)).trans (hf u)
  obtain ⟨h2,h3⟩ := own_layer hs hr ha.range h1.symm
  obtain ⟨stat,side,_⟩ := hk h2
  rw [stat] at h0
  refine ⟨same,fun w => ?_,(hh h3).1,side,(hh h3).2,?_⟩
  · rw [run,stat,same,h0]
  · exact (F.opening p q ⟨le_rfl,zero_lt_one⟩ h0).2.2.2

include F in

theorem matching (p q : B.Mark) (hp : p.ordinary) (hq : q.ordinary)
    (ha : Active J.start (J.angle u)) (hL : Shallow L u)
    (h : run t p.rear u (J::L) (p.openAt 0) = run t q.rear u (J::L) (q.openAt 0)) :
    p.rear = q.rear ∧ p.openAt 0 = q.openAt 0 := by
  have ne (x y : B.Mark) (hx : x.ordinary) (hy : y.ordinary)
      (ex : x.rear = false) (ey : y.rear = true) :
      run t x.rear u (J::L) (x.openAt 0) ≠ run t y.rear u (J::L) (y.openAt 0) := by
    obtain ⟨r,_,he,_⟩ := F.child_ray x hx
    obtain ⟨s,hs,hf,_⟩ := F.child_ray y hy
    have he' := he u
    have hf' := hf u
    rw [ex] at he' ⊢
    rw [ey] at hf' ⊢
    have gap := opposite (a := true) (b := true) ha A.thick hs he' hf'
    rw [J.rigid] at gap
    exact hL.separated A.thick gap
  have same : p.rear = q.rear := by
    cases a : p.rear <;> cases b : q.rear
    · rfl
    · exact (ne p q hp hq a b h).elim
    · exact (ne q p hq hp b a h.symm).elim
    · rfl
  rw [same] at h
  exact ⟨same,run_injective _ _ _ _ h⟩

end Joint.Fit
#print axioms Joint.Fit.closed
#print axioms Joint.Fit.opening
#print axioms Joint.Fit.active
#print axioms Joint.Fit.matching
end SaddleShell.DividerMotion
