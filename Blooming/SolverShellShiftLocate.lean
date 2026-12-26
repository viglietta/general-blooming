import SolverShellShiftWingLoop
import SolverShellShiftOrdinal

noncomputable section
namespace FreeNet.Distributed.DividerSpine
open SaddlePolygon SaddlePolygon.Boundary
set_option maxHeartbeats 350000

namespace Trail

def Has (L : Trail) (j : ℕ) (a : Point) : Prop := j ≤ L.steps ∧ L.pt j = a

variable {L R : Trail} {j k : ℕ} {a b : Point}
    {K : Set Point} {P : Outline K}

theorem Has.first (h : L.Has j a) (R : Trail) : (L.join R).Has j a :=
  ⟨by have := h.1; dsimp [join]; omega,by simp only [join,ite_eq_left h.1,h.2]⟩

theorem Has.second (h : R.Has j a) (L : Trail) : (L.join R).Has (L.steps+1+j) a := by
  have e := h.1
  constructor
  · dsimp [join]; omega
  simp only [join,ite_eq_right (by omega : ¬ L.steps+1+j ≤ L.steps),Nat.add_sub_cancel_left,h.2]

theorem Has.reverse (h : L.Has j a) : L.rev.Has (L.steps-j) a :=
  ⟨Nat.sub_le _ _,by simp only [rev,Nat.sub_sub_self h.1,h.2]⟩

theorem Has.shift (h : L.Has j a) (u : j = k) : L.Has k a := u ▸ h

theorem Loop.locate (h : Loop P a L) {i v : P.Vertex} (e : i = h.start) (t : L.Has j v.val) :
    P.ordinal i v = j+1 := by
  subst i
  let u : P.Index h.start := ⟨j+1,by rw [h.period]; have := t.1; omega⟩
  have g : P.labels h.start u = v := Subtype.ext ((h.follow j t.1).trans t.2)
  rw [← g]
  exact P.ordinal_at h.start u

end Trail

namespace Chain
variable (C : Chain) (s : Bool) {a b j : ℕ}

theorem near_address (l : a ≤ j) (h : j ≤ b) :
    (C.runTo s a b).Has (2*(j-a)) (C.nearEnd s j) := by
  have t : (C.rails s a b).Has (2*(j-a)) (C.nearEnd s j) := by
    constructor
    · dsimp [rails]; omega
    simp only [rails]
    rw [ite_eq_left (by omega : 2*(j-a)%2=0),show a+2*(j-a)/2=j by omega]
  unfold runTo
  split
  · exact t.first _
  exact t

theorem far_address (l : a ≤ j) (h : j ≤ b) :
    (C.runTo s a b).Has (2*(j-a)+1) (C.farEnd s j) := by
  have t : (C.rails s a b).Has (2*(j-a)+1) (C.farEnd s j) := by
    constructor
    · dsimp [rails]; omega
    simp only [rails]
    rw [ite_eq_right (by omega : ¬ (2*(j-a)+1)%2=0),show a+(2*(j-a)+1)/2=j by omega]
  unfold runTo
  split
  · exact t.first _
  exact t

theorem entry_address (a : ℕ) (t : b < C.n) :
    (C.runTo s a b).Has ((C.rails s a b).steps+1) (C.entry s b) := by
  rw [runTo,ite_eq_left t]
  exact Trail.Has.second (R:=Trail.pair (C.entry s b) (C.outlet s b))
    (j:=0) ⟨Nat.zero_le _,rfl⟩ _

theorem exit_address (a : ℕ) (t : b < C.n) :
    (C.runTo s a b).Has ((C.rails s a b).steps+1+1) (C.outlet s b) := by
  rw [runTo,ite_eq_left t]
  exact Trail.Has.second (R:=Trail.pair (C.entry s b) (C.outlet s b))
    (j:=1) ⟨le_rfl,rfl⟩ _

#print axioms near_address
#print axioms exit_address
end Chain
end FreeNet.Distributed.DividerSpine
