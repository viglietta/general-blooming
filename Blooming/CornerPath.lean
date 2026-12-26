import CornerLift

noncomputable section
namespace FiniteDrawing.Corner
open SaddleShell

variable {F : Type} (D : Data F)

abbrev State := ∀ d : F, ↥(D d) → Point
def start : State D := fun _ j => j.val.1
def finish : State D := fun _ j => j.val.2

def Good (r : ContactPolicy) (x : State D) :=
  (∀ d, Rigid (x d)) ∧
  (∀ d e, ∀ P ∈ polygon D d, P ∈ polygon D e →
    ∀ Z, Lift (finish D d) P Z → Lift (finish D e) P Z →
    ∀ X Y, Lift (x d) P X → Lift (x e) P Y → X = Y) ∧
  (∀ d e, ∀ P ∈ polygon D d, ∀ Q ∈ polygon D e,
    ∀ X, Lift (x d) P X → Lift (x e) Q X → legal D r d e P Q)

structure Path (r : ContactPolicy) where
  pos : ℝ → State D
  cont : ∀ d j, Continuous (fun t => pos t d j)
  begins : pos 0 = start D
  ends : pos 4 = finish D
  good : ∀ t ∈ Time, Good D r (pos t)

variable {D} {r : ContactPolicy}

namespace Path
variable (L : Path D r)

theorem construct (d : F) (P : Point) : ∃ f : ℝ → Point,
    Continuous f ∧ (P ∈ polygon D d → ∀ t ∈ Time, Strong (L.pos t d) P (f t)) := by
  by_cases hp : P ∈ polygon D d
  · obtain ⟨f,c,h⟩ := trajectory (fun t => L.pos t d) (L.cont d)
      (fun t ht => (L.good t ht).1 d) hp
    exact ⟨f,c,fun _ => h⟩
  · exact ⟨fun _ => P,continuous_const,fun h => (hp h).elim⟩

def send (d : F) (P : Point) := (L.construct d P).choose

theorem track {d : F} {P : Point} (hp : P ∈ polygon D d) {t : ℝ} (ht : t ∈ Time) :
    Strong (L.pos t d) P (L.send d P t) := (L.construct d P).choose_spec.2 hp t ht

theorem lift {d : F} {P : Point} (hp : P ∈ polygon D d) {t : ℝ} (ht : t ∈ Time) :
    Lift (L.pos t d) P (L.send d P t) := (L.track hp ht).lift ((L.good t ht).1 d)

theorem terminal {d : F} {P : Point} (hp : P ∈ polygon D d) :
    Lift (finish D d) P (L.send d P 4) := by
  rw [← L.ends]
  exact L.lift hp ⟨by norm_num,le_rfl⟩

def motion : FiniteDrawing.Motion D r where
  send := L.send
  continuous d P _ := (L.construct d P).choose_spec.1
  start d P hp := by
    apply Eq.symm
    apply (L.track hp ⟨le_rfl,by norm_num⟩).unique
    rw [L.begins]
    intro j; rfl
  finish d v hv := by
    let j : ↥(D d) := ⟨v,hv⟩
    have h := L.terminal (d:=d) (P:=v.1) (vertex j) j
    apply equal
    exact h.trans (by simp [j,sqDist])
  rigid _ _ hp _ hq _ ht := L.track hq ht _ _ (L.lift hp ht)
  retains := by
    intro d e P hp hq eq t ht
    have b := L.terminal hq
    rw [← eq] at b
    exact (L.good t ht).2.1 d e P hp hq _ (L.terminal hp) b _ _ (L.lift hp ht) (L.lift hq ht)
  safe := by
    intro d e P hp Q hq t ht eq
    have b := L.lift hq ht
    rw [← eq] at b
    exact (L.good t ht).2.2 d e P hp Q hq _ (L.lift hp ht) b

end Path
end FiniteDrawing.Corner
