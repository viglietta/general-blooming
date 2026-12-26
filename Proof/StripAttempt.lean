import StripAimInput
import DividerLower

noncomputable section
namespace FreeNet.Distributed.Twelve.Hinge
open SaddleKin SaddleMount SaddleMount.DividerPose DividerTree DividerSpine
open SaddleShell
open scoped Classical
set_option maxHeartbeats 600000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 512

variable {U : Type} [TopologicalSpace U]

variable {n : ℕ} {I : SingleCut.Instance n} {r D : ℝ}
  {Z : Scheme I} {S : Scale I r D} {u : U} {a : Angles I}

namespace Attempts
open Travel SaddleShell.DividerMotion SaddleShell.ActualFaces
open SaddleMount.Strip.Positive (CoordsFit)
variable {m R M ε : ℝ}

def Pins (Z : Scheme I) (S : Scale I r D) (A : Tile I → Original) (m M ε : ℝ) :=
  ∀ i j, Z.link i j → ∃ x y p q,
    let P := pinAt Z S (rest I) j x
    let Q := pinAt Z S (rest I) j y
    m ≤ gap Q P ∧ rad P ≤ M ∧ gap p P ≤ ε ∧ gap q Q ≤ ε ∧
    p ∈ (A i).front ∧ p ∈ (A j).front ∧ q ∈ (A i).front ∧ q ∈ (A j).front

def Near (Z : Scheme I) (S : Scale I r D) (A : Tile I → Original) :=
  ∀ b, ∀ x ∈ Graph.vertices Z S b, ∃ y ∈ (A (.inr b)).front,
    gap (Z.spatial S (Front.dial r (Twelve.home I)) (.inr b) x) y ≤ r^142

structure Sheets (Z : Scheme I) (A : Tile I → Original) (u v : U) (g : Point → ℝ) where
  trace : ∀ i, Trace (A i) U
  start : ∀ i p, p ∈ (A i).front → (trace i).f u p = p
  keeps : ∀ i j, Z.link i j → ∀ p ∈ (A i).front, p ∈ (A j).front → ∀ t, (trace j).f t p = (trace i).f t p
  root : ∀ p ∈ (A (Scheme.root I)).front, (trace (Scheme.root I)).f v p = p
  clear : ∀ t l k, ∀ p ∈ relativeInterior (A (.inr (.inl l))).front,
    ∀ q ∈ relativeInterior (A (.inr (.inr k))).front,
      (trace (.inr (.inl l))).f t p ≠ (trace (.inr (.inr k))).f t q
  flat : ∀ i p, p ∈ (A i).front → g ((trace i).f v p) = 0

namespace Sheets
variable {A : Tile I → Original} {v : U} {g : Point → ℝ} (F : Sheets Z A u v g)

def hold (i : Tile I) := (F.trace i).extend (sample _).some u

theorem identity (i : Tile I) (p : Point) : (F.hold i).f u p = p :=
  (F.trace i).stationary _ _ _ (fun _ _ => rfl) _

theorem agrees (i : Tile I) (t : U) {p} (hp : p ∈ (A i).front) :
    (F.hold i).f t p = (F.trace i).f t p := by
  have a := (F.trace i).agrees (sample _).some u t hp
  rwa [F.start i p hp] at a

theorem returns (p : Point) : (F.hold (.inl none)).f v p = p :=
  (F.trace (Scheme.root I)).stationary _ _ _ (fun p e =>
    (F.start _ _ e).trans (F.root p e).symm) p

def matchesAt (h : Pins Z S A m M ε) : Align.Matches Z S u m M ε where
  sheet := F.hold
  initial := F.identity
  ends i j l := by
    obtain ⟨x,y,p,q,d,b,f,k,pi,pj,qi,qj⟩ := h i j l
    refine ⟨x,y,p,q,d,b,f,k,?_,?_⟩
    · intro t
      rw [F.agrees j t pj,F.agrees i t pi,F.keeps i j l _ pi pj t]
    · intro t
      rw [F.agrees j t qj,F.agrees i t qi,F.keeps i j l _ qi qj t]

end Sheets
end Attempts
end FreeNet.Distributed.Twelve.Hinge
end
