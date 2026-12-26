import SolverFanPlan
import SolverWingFaithful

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
open Crossing (Faithful transport)

namespace Plan
variable (P : Plan a b J W cost) (h : Corners D j a b) (M : FiniteDrawing.Motion D rule)
    {root leaf : Entry a} {l : List J} {R B κ δ : ℝ} {q : Face}

theorem faithful (k : Itinerary P.before P.after root l leaf)
    (orig : ∀ i, Close (coords (P.o i)) B) (wide : R+(2*(l.length:ℝ)+1)*B ≤ W)
    (rad : ∀ c : Corner, Close (c.get q) R) (fit : Faithful κ q leaf.model)
    (budget : κ+(l.length:ℝ)*cost ≤ δ) (x : Time) :
    Faithful δ (transport (P.pose h M root l x) q) (World M j a x leaf.label) := by
  rw [h.located M leaf]
  exact fit.transport (fun c => P.gap h M k orig wide x (c.get q) (rad c)) budget

structure Panel (a : ι → Face) (J : Type) where
  root : Entry a
  path : List J
  model : Face

structure Fits (δ : ℝ) (i : ι) (v : Panel a J) : Prop where
  proper : 0 < Book.Spine.size v.model
  budget : ∃ (e : Entry a) (R B κ : ℝ), e.label = i ∧
    Itinerary P.before P.after v.root v.path e ∧ (∀ k, Close (coords (P.o k)) B) ∧
    R+(2*(v.path.length:ℝ)+1)*B ≤ W ∧ (∀ c : Corner, Close (c.get v.model) R) ∧
    Faithful κ v.model e.model ∧ κ+(v.path.length:ℝ)*cost ≤ δ

structure Display (δ : ℝ) where
  item : ι → Option (Panel a J)
  paid : ∀ i v, item i = some v → P.Fits δ i v

namespace Display
variable {P} (u : P.Display δ)

def screen (x : Time) (i : ι) : Face :=
  match u.item i with
  | none => World M j a x i
  | some v => transport (P.pose h M v.root v.path x) v.model

theorem show_at {i : ι} {v : Panel a J} (m : u.item i = some v) (x : Time) :
    u.screen h M x i = transport (P.pose h M v.root v.path x) v.model := by
  simp only [screen,m]

theorem moving (i : ι) : Book.Spine.Moving fun x => u.screen h M x i := by
  cases y : u.item i with
  | none => simpa only [screen,y] using h.moving M i
  | some v =>
    simp only [screen,y]
    have c := P.cont h M v.root v.path
    refine ⟨c _,c _,c _,fun x => ?_⟩
    rw [(same_lengths (P := P.pose h M v.root v.path x) (b := v.model) rfl).size_eq]
    exact (u.paid i v y).proper

theorem near (nn : 0 ≤ δ) (x : Time) (i : ι) :
    Faithful δ (u.screen h M x i) (World M j a x i) := by
  cases y : u.item i with
  | none =>
    simp only [screen,y]
    exact fun c => (Error.Close.same _).widen nn
  | some v =>
    obtain ⟨e,R,B,κ,rfl,k,o,w,t,p,s⟩ := (u.paid i v y).budget
    rw [u.show_at h M y]
    exact P.faithful h M k o w t p s x

#print axioms near
end Display
end Plan
end TriangleTree.Blade.Joint
