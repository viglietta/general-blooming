import DividerMotionTransport
import ShellChart

noncomputable section
namespace SaddleShell.DividerMotion
open Set

structure Plate (μ t : ℝ) where
  n : ℕ
  K : Fin (n+1) → Side
  F : Panel K μ
  thick : 0 < t
  small : t ≤ radius μ / 2
  E : Placement
  fixed : Option (Fin (n+1))
  legal : Panel.Bridge K fixed

variable {μ t v u : ℝ} {A B : Plate μ t}
namespace Plate
abbrev Edge (A : Plate μ t) := Fin (A.n+1)
def front (A : Plate μ t) : Set Point :=
  {P | ∃ x y, (x,y,(0:ℝ)) ∈ cell A.K ∧ A.E.f (x,y,0) = P}
def foot (A : Plate μ t) : Set Point :=
  {P | ∃ i, A.fixed = some i ∧ ∃ x y, OnSide A.K i x y 0 ∧ A.E.f (x,y,0) = P}

structure Mark (A : Plate μ t) where
  pos : Point
  mode : Option A.Edge
  mat : Panel.Material A.K A.fixed pos mode

namespace Mark
variable (p q : A.Mark)

def localAt (v : ℝ) := Panel.trace A.K t p.pos p.mode v
def openAt (v : ℝ) := A.E.f (p.localAt v)
def height := (p.localAt 0).2.2
def rear : Bool := decide (p.height = t)
def ordinary := p.height = 0 ∨ p.height = t

theorem mem : p.pos ∈ cell A.K := by
  have h := p.mat
  cases e : p.mode <;> rw [e] at h
  · rcases h with ⟨hc,_⟩|⟨_,_,hs⟩
    · exact hc
    · exact hs.1
  · exact h.1.1

theorem cont : Continuous p.openAt := A.E.cont.comp (Panel.trace_continuous _ _ _ _)

theorem start : p.openAt 1 = A.E.f (placed t p.pos) := by
  rw [openAt,localAt,Panel.trace_start p.mat]

theorem rigid (he : p.mode = q.mode) (hv : v ∈ UnitRange) :
    sqDist (p.openAt v) (q.openAt v) = sqDist (p.openAt 1) (q.openAt 1) := by
  rw [p.start,q.start,openAt,openAt,A.E.rigid,A.E.rigid,localAt,localAt,he]
  exact Panel.trace_rigid (he ▸ p.mat) q.mat hv _

theorem contact (hv : v ∈ Ico (0:ℝ) 1) (h : p.openAt v = q.openAt v) :
    p.pos = q.pos ∧ (p.mode = q.mode ∨ p.pos.2.2 = 0) ∧ ∀ u, p.openAt u = q.openAt u := by
  obtain ⟨he,hm⟩ := A.F.trace_contact A.legal p.mat q.mat A.thick hv (A.E.injective h)
  refine ⟨he,hm,fun u => ?_⟩
  simp only [openAt,localAt,he]
  rcases hm with hm | hz
  · rw [hm]
  · rw [he] at hz
    cases p.mode <;> cases q.mode <;> simp [Panel.trace,placed,pose,push,hz]

theorem tube (hv : v ∈ UnitRange) :
    ∃ P ∈ A.front, sqDist (p.openAt v) P ≤ (10*radius μ)^2 := by
  have h := p.mat
  unfold openAt localAt
  cases e : p.mode with
  | none =>
    obtain ⟨x,y,hxy,hb⟩ := A.F.cell_tube (x := p.pos.1) (y := p.pos.2.1)
      (p := p.pos.2.2) p.mem A.thick A.small
    exact ⟨_,⟨x,y,hxy,rfl⟩,(A.E.rigid _ _).le.trans hb⟩
  | some i =>
    rw [e] at h
    obtain ⟨x,y,hxy,hb⟩ := A.F.strip_tube h.1 h.2.1 A.thick A.small hv
    exact ⟨_,⟨x,y,hxy.1,rfl⟩,(A.E.rigid _ _).le.trans hb⟩

theorem sloping (h : ¬p.ordinary) :
    p.mode = none ∧ ∃ i, A.fixed = some i ∧
      OnSide A.K i p.pos.1 p.pos.2.1 p.pos.2.2 ∧ p.pos.2.2 ∈ Ioo (0:ℝ) 1 := by
  have hm := p.mat
  cases e : p.mode with
  | none =>
    have he : p.height = p.pos.2.2*t := by simp [height,localAt,e,Panel.trace,placed]
    have hp : p.pos.2.2 ∈ Ioo (0:ℝ) 1 := by
      have hp : p.pos.2.2 ∈ UnitRange := p.mem.1
      refine ⟨hp.1.lt_of_ne (fun he' => h (.inl ?_)),hp.2.lt_of_ne (fun he' => h (.inr ?_))⟩
      · rw [he,← he',zero_mul]
      · rw [he,he',one_mul]
    rw [e] at hm
    rcases hm with ⟨_,h1|h1⟩|⟨i,hi,hs⟩
    · exact (hp.1.ne' h1).elim
    · exact (hp.2.ne h1).elim
    · exact ⟨rfl,i,hi,hs,hp⟩
  | some i =>
    exfalso
    exact h (.inl (by simp [height,localAt,e,Panel.trace,pose]))

theorem bridge_tube (h : ¬p.ordinary) :
    ∃ P ∈ A.foot, sqDist (p.openAt 0) P ≤ (10*radius μ)^2 := by
  obtain ⟨he,i,hi,hs,_⟩ := p.sloping h
  obtain ⟨x,y,hx,hb⟩ := A.F.strip_tube hs (A.legal i hi).1 A.thick A.small
    (show (1:ℝ) ∈ UnitRange from ⟨zero_le_one,le_rfl⟩)
  rw [pose_start (A.legal i hi).1] at hb
  rw [openAt,localAt,he]
  exact ⟨_,⟨i,hi,x,y,hx,rfl⟩,(A.E.rigid _ _).le.trans hb⟩

theorem depth (h : p.ordinary) : p.height = Joint.dy t p.rear := by
  rcases h with h|h <;> simp [rear,Joint.dy,h,A.thick.ne]

theorem base (h : p.rear = true) : p.mode = none ∧ p.pos.2.2 = 1 := by
  have hr : p.height = t := of_decide_eq_true h
  unfold height localAt at hr
  cases he : p.mode <;> rw [he] at hr
  · exact ⟨rfl,mul_right_cancel₀ A.thick.ne' ((show p.pos.2.2*t = t from hr).trans (one_mul _).symm)⟩
  · simp [Panel.trace,pose,A.thick.ne] at hr

end Mark

def Thin (A : Plate μ t) (j : A.Edge) :=
  ∀ i, 0 < (A.K i).shift → t^2 < (A.K i).shift * (-(A.K j).shift)

theorem radial (p : A.Mark) (ho : p.ordinary) {j : A.Edge} (h : A.Thin j) :
    ∃ r : ℝ, 0 ≤ r ∧
    sectionAt (A.K j) (p.localAt 0) =
      ((if p.rear then -(A.K j).shift else 0)+r, Joint.dy t p.rear) ∧
    (r = 0 → (A.K j).slack p.pos.1 p.pos.2.1 p.pos.2.2 = 0 ∧
      (p.pos.2.2 = 0 ∨ p.pos.2.2 = 1)) := by
  have hw := Panel.trace_wedge p.mat A.thick
    (show (0:ℝ) ∈ Ico (0:ℝ) 1 from ⟨le_rfl,zero_lt_one⟩) j h
  let a := (sectionAt (A.K j) (p.localAt 0)).1
  let b := if p.rear then -(A.K j).shift else 0
  have he : (sectionAt (A.K j) (p.localAt 0)).2 = Joint.dy t p.rear := p.depth ho
  have hh : (sectionAt (A.K j) (p.localAt 0)).2 * (-(A.K j).shift) = b*t := by
    rw [he]
    simp only [b,Joint.dy]
    cases p.rear <;> simp [mul_comm]
  have ha : b ≤ a := le_of_mul_le_mul_right (hh.ge.trans hw.1) A.thick
  refine ⟨a-b,sub_nonneg.mpr ha,Prod.ext (by change a = b+(a-b); ring) he,?_⟩
  intro e
  obtain ⟨hz,hs⟩ := hw.2 (hh.trans (congrArg (· * t) (sub_eq_zero.mp e).symm))
  refine ⟨hs,?_⟩
  have hp : p.height = p.pos.2.2*t := congrArg (fun Z : Point => Z.2.2) hz
  rcases ho with ho|ho
  · exact .inl ((mul_eq_zero.mp (hp.symm.trans ho)).resolve_right A.thick.ne')
  · exact .inr (mul_right_cancel₀ A.thick.ne' ((hp.symm.trans ho).trans (one_mul _).symm))

end Plate
#print axioms Plate.Mark.contact
#print axioms Plate.Mark.tube
#print axioms Plate.radial
end SaddleShell.DividerMotion
