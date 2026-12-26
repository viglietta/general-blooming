import SolverPairedMemory
import SolverProductMatrix

noncomputable section
namespace FreeNet.Distributed.Twelve.ShellScale.Code.Paired.Rim
open SaddleShell SaddleShell.DividerMotion
open SaddleKin (V)
open scoped Classical
set_option maxHeartbeats 400000

variable {ι : Type} (R : Blueprint ι) (μ : ℝ)

def block (a b c : ℝ) : Fin 4 → ℝ :=
  fun j => if j = 0 then a else if j = 1 then b else if j = 2 then 0 else c

def row {i j : ι} (h : R.edge i j) (b : Bool) :=
  let p := R.pair i j h
  let k := p.near b
  let a := slope (p.transmit b)
  block (a * weight R i k false) (a * weight R i k true)
    (a * initial R μ i k + offset μ (p.transmit b))

def update {i j : ι} (h : R.edge i j) : Mat := fun a =>
  if a = 0 then row R μ h false else if a = 1 then row R μ h true else fun _ => 0

theorem compute {i j : ι} (h : R.edge i j) (b : Bool) :
    let p := R.pair i j h
    let v := memory R μ i
    let M := row R μ h b
    M 0*v.x + M 1*v.y + M 2*v.z + M 3 = R.value μ j (p.far b) := by
  let p := R.pair i j h
  have e : R.value μ j (p.far b) = slope (p.transmit b) * R.value μ i (p.near b) +
      offset μ (p.transmit b) := (R.propagate h b μ).trans (send_read μ _ _)
  dsimp only
  rw [e,← restore _ _ _ _ (R.pFree _ _ h b)]
  simp [row,block,read,p]
  ring

theorem step {i j : ι} (h : R.edge i j) :
    act (update R μ h) (memory R μ i) = memory R μ j := by
  rw [memory_edge R μ h]
  ext
  · change coord (update R μ h) (memory R μ i) 0 = _
    simp only [coord,update,ite_true]
    exact compute R μ h false
  · change coord (update R μ h) (memory R μ i) 1 = _
    simp only [coord,update,zero_ne_one.symm,ite_false,ite_true]
    exact compute R μ h true
  · simp [act,coord,update]

def advance (j : ι) : Mat :=
  if h : j = R.hub then fun _ _ => 0 else update R μ (R.parent j h).choose_spec

theorem advance_edge {i j : ι} (h : R.edge i j) :
    advance R μ j = update R μ h := by
  have e : j ≠ R.hub := by
    rintro rfl
    have v := R.path_eq _ _ h
    rw [R.root] at v
    contradiction
  rw [advance,dite_eq_right e]
  obtain rfl := R.unique _ _ _ h (R.parent j e).choose_spec
  rfl

#print axioms step
#print axioms advance_edge
end FreeNet.Distributed.Twelve.ShellScale.Code.Paired.Rim
