import SolverTriangularSerialSum
import SolverShellShiftMiddle

noncomputable section
namespace FreeNet.Distributed.Twelve.ShellScale.Code.Serial
open Complexity Bridge.GateInit Bridge.Emit
open FiniteDrawing.Compile.Serial (Computes)
open ConvexUnfolding.SectionF.RegisteredListFold (encodeList)
open scoped Classical
set_option maxHeartbeats 350000
set_option synthInstance.maxSize 512

variable {U V : Type}

@[instance_reducible] def Layout.via [Layout V] (f : U ≃ V) : Layout U where
  all := (list V).map f.symm
  word := fun i => code (f i)
  unique := (nodup V).map f.symm.injective
  cover := fun i => List.mem_map.mpr ⟨f i,total _,f.symm_apply_apply i⟩

def left : L U ≃ U ⊕ Fin 5 where
  toFun
    | .x i => .inl i
    | .s => .inr 0 | .t => .inr 1 | .u => .inr 2 | .v => .inr 3 | .w => .inr 4
  invFun
    | .inl i => .x i
    | .inr 0 => .s | .inr 1 => .t | .inr 2 => .u | .inr 3 => .v | .inr _ => .w
  left_inv := by intro i; cases i <;> rfl
  right_inv := by
    rintro (i|j)
    · rfl
    · fin_cases j <;> rfl

def right : R U ≃ U ⊕ Fin 3 where
  toFun
    | .b i => .inl i
    | .g => .inr 0 | .p => .inr 1 | .q => .inr 2
  invFun
    | .inl i => .b i
    | .inr 0 => .g | .inr 1 => .p | .inr _ => .q
  left_inv := by intro i; cases i <;> rfl
  right_inv := by
    rintro (i|j)
    · rfl
    · fin_cases j <;> rfl

instance [Layout U] : Layout (L U) := Layout.via left
instance [Layout U] : Layout (R U) := Layout.via right

variable {Ω : Type} {s : Ω → Word} {A D : Ω → Type}
  [∀ x, Layout (A x)] [∀ x, SerialTag (A x)] [∀ x, SerialTag (D x)]

theorem Listed.side (a : Listed s A) (n : ℕ) (e : ∀ x, D x ≃ A x ⊕ Fin n)
    (law : ∀ x i, SerialTag.tag i = Sum.elim (fun j => n + SerialTag.tag j) Fin.val (e x i)) :
    letI : ∀ x, Layout (D x) := fun x => Layout.via (e x)
    Listed s D := by
  let _ : ∀ x, Layout (D x) := fun x => Layout.via (e x)
  constructor
  · apply (a.sum (Listed.fin (Count.const s n))).words.change
    intro x
    change _ = encodeList (((list (A x ⊕ Fin n)).map (e x).symm).map
      (fun i => code (e x i)))
    simp only [List.map_map,Function.comp_def,Equiv.apply_symm_apply]
  · have h := Computes.inner s (labels D)
    have b := a.lift Sigma.fst (Computes.outer s (labels D))
    have t := readSum (A:=fun y : Sigma D => A y.1) (B:=fun _ => Fin n)
      (v:=fun y => e y.1 y.2) h
      (fun _ i => ones (Sum.elim (fun j => n + SerialTag.tag j) Fin.val i))
      (Count.add (Count.const _ n) b.tags)
      (Computes.inner (Computes.extend s (labels D)) (labels (fun _ => Fin n)))
    exact t.change fun y => congrArg ones (law y.1 y.2).symm

theorem Listed.left (a : Listed s A) : Listed s (fun x => L (A x)) :=
  a.side (D:=fun x => L (A x)) 5 (fun _ => Serial.left) (by intro x i; cases i <;> rfl)

theorem Listed.right (a : Listed s A) : Listed s (fun x => R (A x)) :=
  a.side (D:=fun x => R (A x)) 3 (fun _ => Serial.right) (by intro x i; cases i <;> rfl)

#print axioms Listed.left
#print axioms Listed.right
end FreeNet.Distributed.Twelve.ShellScale.Code.Serial
