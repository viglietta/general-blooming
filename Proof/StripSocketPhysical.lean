import StripSocketSlice
import StripSocketCarry

noncomputable section
namespace PairedInteger.Strip
open FreeNet.Distributed FreeNet.Distributed.Twelve
open FreeNet.Distributed.Twelve.ShellScale.Code FreeNet.Distributed.Twelve.ShellScale.Schedule
open SaddleMount.EffectivePlane (Plane meet rear lift err step lift_len)
open SaddleMount.Develop (applyPath Hinge)
open SaddleMount.Strip.Source
open SaddleMount.Strip (parameter Weld path last)
open Socket Complexity ConvexUnfolding
open FiniteDrawing.Compile.Serial (Computes)
open FiniteDrawing.Binary (pack)
open scoped Classical
set_option maxHeartbeats 300000
set_option synthInstance.maxSize 512

theorem moved_err (l : List Hinge) (p q : Vec) :
    err (lift (applyPath l p)) (lift (applyPath l q)) = err (lift p) (lift q) := by
  have e (x y : Vec) : lift x - lift y = lift (x-y) := by ext <;> simp [lift]
  rw [err,err,e,e,lift_len,lift_len,carry_vector l (p-q,0) rfl,carry_dot]

def Socket.Docked (l : List Hinge) (a b c d : Plane) (p : Vec) (k j : ℕ) : Prop :=
  let A := carryPlanes l a
  let B := carryPlanes l b
  let C := carryPlanes l c
  let D := carryPlanes l d
  let v := applyPath l p
  Weld A B C D ∧ err (lift (meet A B C)) (lift v) ≤ step j^2 ∧
    err (lift (rear A B C (-(Socket.width k)^2))) (lift v) ≤ step j^2

theorem Socket.docked {A B N : Plane} {p x : Vec} {k j : ℕ} (l : List Hinge)
    (h : Attached A B N p x k j) :
    Docked l A B (makeSide (parameter k) A N) (result A B N x k) p k j := by
  obtain ⟨w,_,u,v⟩ := h
  refine ⟨carry_weld l w,?_,?_⟩
  · rw [carry_meet l w.first,moved_err]
    exact u
  · rw [carry_rear l w.first,moved_err]
    exact v

variable {m : ℕ} (J : SingleCut.Instance m) (j : ℕ)
  (t : DividerTree.Support (groups J)) (b : Blade J)

def originPlane := rootPlane (datum J) (accuracy J j)
def fixedBlade := rootPlane (socket J b).b (accuracy J j)
def stand := carryPlanes (march J j t) (originPlane J j)
def owner := (build J).D.mount b
def plate := carryPlanes (march J j (owner J b)) (fixedBlade J j b)
def offsetSide (n : Plane) := intervalSide (originPlane J j) (series J j (Socket.turn t))
  (accuracy J j) (headAt J t n) (Socket.depth t) n
def localBand (n : Plane) := makeSide (parameter (accuracy J j)) (originPlane J j) (offsetSide J j t n)
def band (n : Plane) := carryPlanes (march J j t) (localBand J j t n)
def localWall (n : Plane) (x : Vec) := result (originPlane J j) (fixedBlade J j b)
  (offsetSide J j (owner J b) n) x (accuracy J j)
def wall (n : Plane) (x : Vec) := carryPlanes (march J j (owner J b)) (localWall J j b n x)

def ridge := spine (originPlane J j) (series J j (Socket.turn t)) (accuracy J j) (Socket.depth t)

theorem stand_eq : stand J j t = last (ridge J j t) (originPlane J j) :=
  (series_arm J j (Socket.turn t)).plane (depth_bound t)

def Fits (n : Plane) (p x : Vec) : Prop :=
  let C := band J j (owner J b) n
  let D := wall J j b n x
  let A := stand J j (owner J b)
  let B := plate J j b
  let P := applyPath (march J j (owner J b)) p
  let k := accuracy J j
  Weld A B C D ∧ err (lift (meet A B C)) (lift P) ≤ step j^2 ∧
    err (lift (rear A B C (-(Socket.width k)^2))) (lift P) ≤ step j^2 ∧
    Adjusted k n (offsetSide J j (owner J b) n) ∧
    SaddleMount.ExplicitNormal.dot (offsetSide J j (owner J b) n).1 (originPlane J j).1 = 0 ∧
    Focus (originPlane J j) (fixedBlade J j b) (offsetSide J j (owner J b) n)
      (localWall J j b n x) x k

def PairedEnds : Prop :=
  let z := socket J b
  Fits J j b z.before z.p (z.x-z.p) ∧ Fits J j b z.after z.q (z.y-z.q)

theorem fit_target {n : Plane} {p x : Vec}
    (v : Target (datum J) (socket J b).b n p x)
    (h : budget (datum J) (socket J b).b n p x ≤ allowance (socket J b)) :
    Fits J j b n p x := by
  let t := owner J b
  obtain ⟨u,w,g⟩ := (series_arm J j (Socket.turn t)).interval_bound
    (head_le J t n) (depth_bound t) v h (series_bound J b j)
  have d := docked (march J j t) g
  exact ⟨d.1,d.2.1,d.2.2,u,w,g.2.1⟩

theorem paired_ends : PairedEnds J j b := by
  have v := (socket_spec J b).1.target
  exact ⟨fit_target J j b v.1 (Nat.le_add_right _ _),fit_target J j b v.2 (Nat.le_add_left _ _)⟩

#print axioms paired_ends
end PairedInteger.Strip
end
