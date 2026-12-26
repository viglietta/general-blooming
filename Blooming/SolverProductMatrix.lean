import SolverProductFour

namespace FreeNet.Distributed.Twelve.ShellScale.Code
open Complexity Physical SaddleKin
open FiniteDrawing.Compile.Serial (Computes)
noncomputable section

abbrev Mat := Fin 4 → Fin 4 → ℝ
def coord (M : Mat) (p : V) (i : Fin 4) :=
  M i 0*p.x + M i 1*p.y + M i 2*p.z + M i 3

def act (M : Mat) (p : V) : V := ⟨coord M p 0,coord M p 1,coord M p 2⟩

namespace Balanced
abbrev ArrayCode := Four (Four Formula)

def encode := four (four Formula.code)
def value (U : ArrayCode) : Mat := fun i j => (U i j).eval

def compose (U W : ArrayCode) : ArrayCode := fun i j =>
  add (add (add (mul (W i 0) (U 0 j)) (mul (W i 1) (U 1 j))) (mul (W i 2) (U 2 j)))
    (if j = 3 then W i 3 else nilF)

def identity : ArrayCode := fun i j => if i = j then one else nilF

theorem nil_eval : nilF.eval = 0 := by
  simp [nilF,Formula.eval,Bridge.Controller.value]

theorem id_act (p : V) : act (value identity) p = p := by
  cases p
  simp [act,coord,value,identity,one_exact,nil_eval]

theorem composed (U W : ArrayCode) (p : V) :
    act (value (compose U W)) p = act (value W) (act (value U) p) := by
  simp [act,coord,value,compose,add,mul,Formula.eval,applyOp,nil_eval]
  exact ⟨by ring,by ring,by ring⟩

variable {X : Type} {s : X → Word} {u : X → ArrayCode}

theorem encode_time : Computes s (fun x => encode (u x)) ↔
    ∀ i j, Computes s (fun x => (u x i j).code) := by
  unfold encode
  rw [four_time]
  exact forall_congr' (fun _ => four_time _)

theorem result {p : X → V} (u : X → ArrayCode)
    (a : Computes s (fun x => encode (u x))) (b : VectorData s p) :
    VectorData s (fun x => act (value (u x)) (p x)) := by
  have entry (i j) : Scalar s (fun x => value (u x) i j) :=
    ⟨fun x => u x i j,encode_time.mp a i j,fun _ => rfl⟩
  have row (i) : Scalar s (fun x => coord (value (u x)) (p x) i) :=
    ((((entry i 0).mul b.fst).add ((entry i 1).mul b.snd)).add ((entry i 2).mul b.thd)).add
      (entry i 3)
  exact ⟨row 0,row 1,row 2⟩

#print axioms id_act
#print axioms composed
#print axioms result
end Balanced
end
end FreeNet.Distributed.Twelve.ShellScale.Code
