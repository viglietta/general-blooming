import SolverRelayResult
import SolverDescentSolve

namespace Bridge.Workspace.Relay
open Complexity FiniteDrawing.FiniteZero Thom
open Emit (ones ones_length)
noncomputable section
variable {X : Type} {D : Data X} {s : X → Word} {N : X → ℕ}

structure Machine (D : Data X) (s : X → Word) (N : X → ℕ) where
  dim : Space s (fun x => ones (D.n x))
  codes : CoordinateCodes s D.n D.p N

namespace Machine
variable (M : Machine D s N)

def packet (u : Word) (k : ℕ) (b c : Bool) (z w : Word) :=
  pairWords u (pairWords (ones k) (pairWords [b] (pairWords [c] (pairWords z w))))

def code (a : Task D) := packet (s a.x) a.k a.stop a.result
  (M.codes.code a.x a.z) (M.codes.code a.x a.w)

def liveCode (a : Live D) := M.code a.val

def room (x : X) := 2 * (s x).length + 2 * D.n x + 3 * M.codes.bits x + 9

theorem bound (a : Task D) : (M.code a).length ≤ M.room a.x := by
  simp only [code,packet,pairWords_length,List.length_cons,List.length_nil,ones_length,
    CoordinateCodes.length,room]
  have h := a.le
  omega

theorem room_space : Space s (fun x => ones (M.room x)) :=
  ((((Space.unaryConst s 2).unaryMul (Space.id s).unaryLength).unaryAdd
    ((Space.unaryConst s 2).unaryMul M.dim)).unaryAdd
    ((Space.unaryConst s 3).unaryMul M.codes.width)).unaryAdd (Space.unaryConst s 9)

theorem unpack :
    Space M.code (fun a => s a.x) ∧
    Space M.code (fun a => ones a.k) ∧
    Space M.code (fun a => [a.stop]) ∧ Space M.code (fun a => [a.result]) ∧
    Space M.code (fun a => M.codes.code a.x a.z) ∧ Space M.code (fun a => M.codes.code a.x a.w) := by
  have h : Space M.code (fun a => pairWords (s a.x) (pairWords (ones a.k)
    (pairWords [a.stop] (pairWords [a.result]
      (pairWords (M.codes.code a.x a.z) (M.codes.code a.x a.w)))))) := Space.id _
  have rest := h.sndField.sndField
  exact ⟨h.fstField,h.sndField.fstField,rest.fstField,rest.sndField.fstField,
    rest.sndField.sndField.fstField,rest.sndField.sndField.sndField⟩

theorem read : VectorRead (n:=fun a : Task D => D.n a.x) M.code (fun a => a.z) ∧
    VectorRead (n:=fun a : Task D => D.n a.x) M.code (fun a => a.w) := by
  obtain ⟨ctx,_,_,_,l,r⟩ := M.unpack
  constructor
  · exact M.codes.read (z:=fun a : Task D => a.z) Task.x ctx (fun _ => le_rfl)
      (fun a => a.left) l
  · exact M.codes.read (z:=fun a : Task D => a.w) Task.x ctx (fun _ => le_rfl)
      (fun a => a.right) r

def family (d : Sweeps D) : Descent.Family (Task D) X :=
  ⟨M.code,Task.x,Task.rank,accepts d⟩

def step (d : Sweeps D) (a : (M.family d).Live) : (M.family d).Step a :=
  ⟨(d a).w+1,src d a,dst d a,child d a,keep d a,down d a,rule d a⟩

#print axioms read
end Machine
end
end Bridge.Workspace.Relay
