import SourceEmitKeys

namespace FreeNet.Source.Wire
open Complexity ConvexUnfolding Bridge Bridge.GateInit
open SectionF.RegisteredListFold (encodeList)
open Bridge.SourceSpace (branch)
open SingleCut

variable {n : Nat}

def encodeGate {α : Type} (s : α → Word) : Gate α → Word
  | .idle => [false,false]
  | .unary i => false :: true :: s i
  | .both i j k => true :: false :: encodeList [s i,s j,s k]
  | .any i j k => true :: true :: encodeList [s i,s j,s k]

def tie (live : Bool) (p : Port) (i : Tag) : Gate Ref :=
  if live then .both (.aux p false) (.lit i) (.aux .anchor true) else .idle

def template (live : Bool) : Test → Gate Ref
  | .fixed => .unary (.aux .anchor true)
  | .outer => .any (.aux .x true) (.aux .u true) (.aux .z true)
  | .inner => .any (.aux .w true) (.aux .u false) (.aux .c true)
  | .banXZ => .both (.aux .x false) (.aux .z false) (.aux .anchor true)
  | .banWC => .both (.aux .w false) (.aux .c false) (.aux .anchor true)
  | .bindX => tie live .x .a
  | .bindZ => tie live .z .b
  | .bindWA => tie live .w .a
  | .bindWB => tie live .w .b
  | .bindC => tie live .c .c

def writeGate (t : Test) (w : Word) :=
  if coherent w then encodeGate (writeRef w) (template true t)
  else encodeGate (writeRef w) (template false t)

theorem gateRecord_poly (g : Gate Ref) :
    PolyTime (fun w => encodeGate (writeRef w) g) := by
  cases g with
  | idle => exact const_poly [false,false]
  | unary i => exact cat_poly (const_poly [false,true]) (ref_poly i)
  | both i j k =>
    exact cat_poly (const_poly [true,false])
      (pair_poly (ref_poly i) (pair_poly (ref_poly j) (pair_poly (ref_poly k) (const_poly []))))
  | any i j k =>
    exact cat_poly (const_poly [true,true])
      (pair_poly (ref_poly i) (pair_poly (ref_poly j) (pair_poly (ref_poly k) (const_poly []))))

theorem gate_poly (t : Test) : PolyTime (writeGate t) :=
  branch coherent_poly (gateRecord_poly (template true t)) (gateRecord_poly (template false t))

noncomputable def gateSpec (I : Instance n) (j : Marked.Clauses I) (t : Test) :=
  encodeGate (fun e => signed I e ((Marked.net I).pos (j,t) e)) ((Marked.net I).gate (j,t))

theorem gate_spec (I : Instance n) (j : Marked.Clauses I) (t : Test) :
    writeGate t (packet I j) = gateSpec I j t := by
  rw [writeGate,ref_spec]
  by_cases h : Consistent (Marked.table I j)
  · rw [ite_eq_left ((coherent_spec I j).mpr h)]
    cases t <;> simp only [template,gateSpec,Marked.net,directed,machine,gateAt,binding,h,
      ite_true] <;> rfl
  · rw [ite_eq_right (mt (coherent_spec I j).mp h)]
    cases t <;> simp only [template,gateSpec,Marked.net,directed,machine,gateAt,binding,h,
      ite_false] <;> rfl

end FreeNet.Source.Wire
