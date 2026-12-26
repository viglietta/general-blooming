import SolverFanPlan
import SolverWingPageSystem

noncomputable section
namespace TriangleTree.Blade.Joint
open SaddleKin (V coords)
open SaddleShell (Point Placement)
open FreeNet (Spin turnAt)
open Error (Close allowance slope)
set_option maxHeartbeats 340000

variable {ι α : Type} {a b : ι → Face} {D : FiniteDrawing.Data α}
    {rule : SaddleShell.ContactPolicy} {j : ι → α}
    {e f : Entry a} {d o : V} {z : Spin} {W cost : ℝ}

variable {J : Type}

namespace Plan
variable (P : Plan a b J W cost) (h : Corners D j a b) (M : FiniteDrawing.Motion D rule)
    {root leaf : Entry a} {l k : List J}

def initial (root : Entry a) (l : List J) : Placement :=
  chain root.start P.d P.o P.z (fun i => (P.proof i).valid) l

private theorem same_chain (Q : Placement) (d o : J → V) {x y : J → Spin}
    (eq : x = y) (u : ∀ i, FreeNet.Spin.valid (d i) (x i))
    (v : ∀ i, FreeNet.Spin.valid (d i) (y i)) (l : List J) :
    chain Q d o x u l = chain Q d o y v l := by
  subst y
  rfl

theorem begins (root : Entry a) (l : List J) :
    P.pose h M root l zero = P.initial root l := by
  have a : (fun i => (P.read h M i).spin zero) = P.z :=
    funext fun i => (P.read h M i).start
  unfold pose
  rw [h.origin]
  exact same_chain root.start P.d P.o a (fun i => (P.read h M i).valid zero)
    (fun i => (P.proof i).valid) l

theorem initial_path (m : Itinerary P.before P.after root l leaf) :
    P.initial root l = leaf.start :=
  chain_start P.d P.o P.z (fun i => (P.proof i).valid) (m.map Entry.start)
    (fun i => (P.proof i).origin)

def Keeps (l k : List J) (p : Point) : Prop :=
  ∃ m, k = l ++ m ∧ ∀ i ∈ m, ∃ t, p = line (P.d i) (P.o i) t

theorem keep {p : Point} (y : P.Keeps l k p) (root : Entry a) (x : Time) :
    (P.pose h M root k x).f p = (P.pose h M root l x).f p := by
  obtain ⟨m,rfl,t⟩ := y
  exact P.persist h M root l m p t x

structure Joins (root : Entry a) (l k : List J) (d o : V) (z : Spin) : Prop where
  along : ∃ t u : ℝ, t ≠ u ∧ P.Keeps l k (line d o t) ∧ P.Keeps l k (line d o u)
  origin : ∀ q, (P.initial root k).f (coords q) =
    (P.initial root l).f (coords (turnAt d z o q))

theorem pin (m : P.Joins root l k d o z) :
    Crossing.Pin (P.pose h M root l) (P.pose h M root k) d o zero z := by
  obtain ⟨t,u,v,s,r⟩ := m.along
  refine ⟨P.cont h M root l,P.cont h M root k,⟨t,u,v,
    fun x => (P.keep h M s root x).symm,fun x => (P.keep h M r root x).symm⟩,?_⟩
  intro q
  rw [P.begins,P.begins]
  exact m.origin q

theorem route {H : Type} {A B : H → List J} {m : List H}
    (root : Entry a) (t : Itinerary A B l m k) :
    Crossing.Route (P.pose h M root ∘ A) (P.pose h M root ∘ B)
      (P.pose h M root l) m (P.pose h M root k) := by
  induction t with
  | done => exact .done
  | next _ ih => exact .next ih

#print axioms pin
end Plan
end TriangleTree.Blade.Joint
