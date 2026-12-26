import SolverFanNearJoint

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

structure Plan (a b : ι → Face) (J : Type) (W cost : ℝ) where
  before : J → Entry a
  after : J → Entry a
  d : J → V
  o : J → V
  z : J → Spin
  proof : ∀ i, NearJoint b (before i) (after i) (d i) (o i) (z i) W cost

variable {J : Type}

theorem chain_fixed (d o : J → V) (z : J → Spin) (v : ∀i, FreeNet.Spin.valid (d i) (z i))
    (P : Placement) (l : List J) (p : Point)
    (m : ∀ i ∈ l, ∃ t, p = line (d i) (o i) t) :
    (chain P d o z v l).f p = P.f p := by
  induction l generalizing P with
  | nil => rfl
  | cons i l ih =>
    have eq := ih (shadow P (d i) (o i) (z i) (v i)) (fun k hk => m k (List.mem_cons_of_mem _ hk))
    refine eq.trans ?_
    obtain ⟨t,e⟩ := m i (by simp)
    rw [e]
    exact congrArg P.f (spin_fixed (d i) (o i) (z i) t)

namespace Plan
variable (P : Plan a b J W cost) (h : Corners D j a b) (M : FiniteDrawing.Motion D rule)
    {root leaf : Entry a} {l : List J} {B R : ℝ}

def read (i : J) := h.track M (P.proof i)

def pose (root : Entry a) (l : List J) (x : Time) : Placement :=
  chain (h.frame M root x) P.d P.o (fun i => (P.read h M i).spin x)
    (fun i => (P.read h M i).valid x) l

theorem cont (root : Entry a) (l : List J) : ContinuousAtPoints (P.pose h M root l) :=
  chain_cont (h.cont M root) P.d P.o (fun i => (P.read h M i).cont)
    (fun i => (P.read h M i).valid) l

theorem start (k : Itinerary P.before P.after root l leaf) :
    P.pose h M root l zero = leaf.start := by
  unfold pose
  rw [h.origin]
  refine chain_start P.d P.o _ _ (k.map Entry.start) ?_
  intro i q
  rw [(P.read h M i).start]
  exact (P.proof i).origin q

theorem gap (k : Itinerary P.before P.after root l leaf)
    (orig : ∀ i, Close (coords (P.o i)) B) (wide : R+(2*(l.length:ℝ)+1)*B ≤ W)
    (x : Time) (p : Point) (hp : Close p R) :
    Close ((h.frame M leaf x).f p - (P.pose h M root l x).f p) ((l.length:ℝ)*cost) :=
  path_error P.d P.o (fun i => (P.read h M i).spin x) (fun i => (P.read h M i).valid x)
    (q := SaddleKin.point p) (k.map (fun e => h.frame M e x)) orig
    (fun i => (P.read h M i).gap x) hp wide

theorem persist (root : Entry a) (l m : List J) (p : Point)
    (marks : ∀ i ∈ m, ∃ t, p = line (P.d i) (P.o i) t) (x : Time) :
    (P.pose h M root (l++m) x).f p = (P.pose h M root l x).f p := by
  unfold pose chain
  rw [List.foldl_append]
  exact chain_fixed P.d P.o (fun i => (P.read h M i).spin x)
    (fun i => (P.read h M i).valid x) _ m p marks

#print axioms persist
#print axioms gap
end Plan
end TriangleTree.Blade.Joint
