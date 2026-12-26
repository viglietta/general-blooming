import SolverWingProductRead
import SolverFanJointExtract

noncomputable section
namespace TriangleTree.Crossing
open SaddleMount.DividerSolve
set_option maxHeartbeats 500000

open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open Comparisons Comparisons.Pattern Comparisons.Wing
open Book.Attach Balance.Zigzag
open SaddleShell (Placement)
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 100000

variable {k : ℕ} {I : SingleCut.Instance k} {r H : ℝ}
  {S : Space r (Fintype.card (A I))} {T : Space r (Fintype.card (B I))}

open FanSample (rowTurns colTurns rowChart colChart bound rowSlot colSlot)
open SaddleKin (leftD rightD leftH rightH intercept)
open SaddleMount.DividerPose (Pivot Site)
open SaddleKin (V sq)
variable {U : Type} [TopologicalSpace U]

open Blade.Joint
open SaddleKin (coords)
variable {n : ℕ} {C : Balance.Chain n} {d : SaddleKin.Side} {s : U}

structure Pin (E F : U → Placement) (d o : V) (s : U) (z : Spin) : Prop where
  first : ContinuousAtPoints E
  second : ContinuousAtPoints F
  along : ∃ t u : ℝ, t ≠ u ∧
    (∀ x, (E x).f (line d o t) = (F x).f (line d o t)) ∧
    (∀ x, (E x).f (line d o u) = (F x).f (line d o u))
  origin : ∀ q, (F s).f (coords q) = (E s).f (coords (turnAt d z o q))

theorem Pin.measure [PreconnectedSpace U] {E F : U → Placement} {w o : V} {z : Spin}
    (a : Pin E F w o s z) (h : 0 < sq w) (p : Spin.valid w z) :
    ∃ R : Spun U w, R.spin s = z ∧
      ∀ x q, (F x).f (coords q) = (E x).f (coords (R.angle o x q)) := by
  obtain ⟨_,_,ne,lo,hi⟩ := a.along
  obtain ⟨g,c,e,f⟩ := extract a.first a.second h ne lo hi p a.origin
  exact ⟨⟨g,c,fun x => (f x).1⟩,e,fun x => (f x).2⟩

inductive Route {J : Type} (E F : J → U → Placement) :
    (U → Placement) → List J → (U → Placement) → Prop
  | done {A} : Route E F A [] A
  | next {j l A} : Route E F (F j) l A → Route E F (E j) (j::l) A

variable {E F : Cut n → U → Placement}

def Hand.Reads (h : Hand U C d r) (E F : Cut n → U → Placement) :=
  ∀ j x q, (F j x).f (coords q) =
    (E j x).f (coords ((h.arm j).angle (supportAxis C d r j).o x q))

theorem Route.propagate {h : Hand U C d r} {A B : U → Placement} {l : List (Cut n)}
    (t : Route E F A l B) (a : h.Reads E F) (x : U) (p : V) :
    (B x).f (coords p) = (A x).f (coords (h.action x l p)) := by
  induction t with
  | done => rfl
  | @next j l B _ ih =>
    exact ih.trans (a j x (h.action x l p))

theorem Hand.recover [PreconnectedSpace U]
    (pin : ∀ j, Pin (E j) (F j) (supportAxis C d r j).d (supportAxis C d r j).o s (0,0)) :
    ∃ h : Hand U C d r, (∀ j, (h.arm j).spin s = (0,0)) ∧ h.Reads E F := by
  have a (j : Cut n) := (pin j).measure
    (by rw [support_one]; exact zero_lt_one) (by simp [Spin.valid])
  choose v e g using a
  exact ⟨⟨v⟩,e,g⟩

#print axioms Hand.recover
#print axioms Route.propagate
end TriangleTree.Crossing
