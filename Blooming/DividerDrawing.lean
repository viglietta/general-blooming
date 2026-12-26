import DividerPhaseInsideShell

noncomputable section
namespace FreeNet.Distributed.Twelve
open SaddleShell SaddleShell.ActualFaces
open scoped Classical
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 512

abbrev Time := Set.Icc (0:ℝ) 4
def first : Time := ⟨0,le_rfl,by norm_num⟩
def last : Time := ⟨4,by norm_num,le_rfl⟩

structure Drawing (F : Type) where
  face : F → Set Point
  adj : F → F → Prop
  flat : F → Point → Point

namespace Drawing
variable {F U : Type} [TopologicalSpace U]
structure Attempt (W : Drawing F) (a b : U) where
  move : F → U → Point → Point
  cont : ∀ d, ∀ P ∈ W.face d, Continuous fun t => move d t P
  rigid : ∀ d t, ∀ P ∈ W.face d, ∀ Q ∈ W.face d, sqDist (move d t P) (move d t Q) = sqDist P Q
  start : ∀ d, ∀ P ∈ W.face d, move d a P = P
  finish : ∀ d, ∀ P ∈ W.face d, move d b P = W.flat d P
  keeps : ∀ d e, W.adj d e → ∀ P ∈ W.face d, P ∈ W.face e → ∀ t, move d t P = move e t P

variable {W : Drawing F} {a b : U}
def Attempt.clear (M : W.Attempt a b) :=
  ∀ t d e, d ≠ e → ∀ P ∈ relativeInterior (W.face d), ∀ Q ∈ relativeInterior (W.face e),
    M.move d t P ≠ M.move e t Q

def Attempt.clean (M : W.Attempt first last) :=
  ∀ t : Time, 0 < t.val → ∀ d e, ∀ P ∈ W.face d, ∀ Q ∈ W.face e,
    M.move d t P = M.move e t Q ↔ W.flat d P = W.flat e Q

def Attempt.original (M : W.Attempt first last) :=
  ∀ t d e, ∀ P ∈ W.face d, ∀ Q ∈ W.face e, M.move d t P = M.move e t Q → P = Q

def Attempt.collision (M : W.Attempt first last) :=
  ∃ t : Time, 0 < t.val ∧ t.val < 4 ∧ ∃ d e, d ≠ e ∧
    ∃ P ∈ relativeInterior (W.face d), ∃ Q ∈ relativeInterior (W.face e),
      M.move d t P = M.move e t Q

inductive Rule
  | interior
  | original
  | strict

def Allows (M : W.Attempt first last) : Rule → Prop
  | .interior => M.clear
  | .original => M.original
  | .strict => M.clean

def Blooms (W : Drawing F) (r : Rule) := ∃ M : W.Attempt first last, Allows M r

end Drawing
end FreeNet.Distributed.Twelve

namespace FreeNet.Distributed.DividerTree.Slabs.Actual
open SaddleShell SaddleShell.DividerMotion SaddleShell.ActualFaces Twelve
open scoped Classical
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 512

variable {q : ℕ} {B : Type} {μ t : ℝ} {m : B → Support q}
  {T : Tree (Panel q B) μ t} (X : Actual m T)

def data : Drawing X.layout.Face := ⟨X.polygon,X.layout.Adj,X.net⟩

theorem kept {d e : X.layout.Face} (a : X.layout.Adj d e) {P}
    (hp : P ∈ X.polygon d) (hq : P ∈ X.polygon e) : X.labels.linked P d e :=
  Relation.ReflTransGen.single ⟨a,(X.contains P _).mp hp,(X.contains P _).mp hq⟩

def pathOf (H : X.ExactBloom) : X.data.Attempt first last where
  move d s P := X.move d P s.val
  cont _ _ hp := (H.continuous _ _ hp).comp continuous_subtypeVal
  rigid _ s _ hp _ hq := H.rigid _ _ hp _ hq _ s.property
  start := H.start
  finish := H.finish
  keeps d e a P hp hq s := by
    rcases s.property.1.eq_or_lt with z|z
    · rw [← z,H.start _ _ hp,H.start _ _ hq]
    exact (H.exact_contacts _ _ _ hp _ hq _ ⟨z,s.property.2⟩).mpr ⟨rfl,X.kept a hp hq⟩

theorem path_clean (h0 : T.Safe 0) (h1 : T.Safe 1) (H : X.ExactBloom) : (X.pathOf H).clean := by
  intro s hs d e P hp Q hq
  exact (H.exact_contacts _ _ _ hp _ hq _ ⟨hs,s.property.2⟩).trans (X.net_exact h0 h1 hp hq).symm

#print axioms path_clean
end FreeNet.Distributed.DividerTree.Slabs.Actual
