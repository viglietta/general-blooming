import SourceEmitTests

namespace FreeNet.Source.Wire
open Complexity ConvexUnfolding Bridge Bridge.GateInit
open SectionF.RegisteredListFold (encodeList)
open SectionI.Reg (mapWith_spec rangeW rangeW_polyTime)
open Bridge.Emit (ones cnf cnf_spec cnf_poly variables_spec variables_poly
  across across_poly)
open SingleCut

variable {n : Nat}

def ports : List Port := [.x,.z,.u,.w,.c,.anchor]
def tests : List Test := [.fixed,.outer,.inner,.banXZ,.banWC,.bindX,.bindZ,.bindWA,.bindWB,.bindC]

theorem ports_cover (p : Port) : p ∈ ports := by cases p <;> simp [ports]
theorem tests_cover (t : Test) : t ∈ tests := by cases t <;> simp [tests]
theorem ports_unique : ports.Nodup := by decide
theorem tests_unique : tests.Nodup := by decide

def writeList {α : Type} (xs : List α) (f : α → Word → Word) (w : Word) :=
  encodeList (xs.map fun x => f x w)

theorem writeList_poly {α : Type} (xs : List α) {f : α → Word → Word}
    (h : ∀ x, PolyTime (f x)) : PolyTime (writeList xs f) := by
  induction xs with
  | nil => exact const_poly []
  | cons x _ ih => exact pair_poly (h x) ih

def writeBlock (w : Word) := pairWords (writeList ports writePin w) (writeList tests writeGate w)

theorem block_poly : PolyTime writeBlock :=
  pair_poly (writeList_poly ports pin_poly) (writeList_poly tests gate_poly)

noncomputable def blockSpec (I : Instance n) (j : Marked.Clauses I) :=
  pairWords (encodeList (ports.map fun p => startWord I (pin j p)))
    (encodeList (tests.map (gateSpec I j)))

theorem block_spec (I : Instance n) (j : Marked.Clauses I) :
    writeBlock (packet I j) = blockSpec I j := by
  simp only [writeBlock,writeList,pin_spec,gate_spec,blockSpec]

def clausesCount (w : Word) := Emit.size (cnf w)
def indices (w : Word) := rangeW (clausesCount w)

theorem count_poly : PolyTime clausesCount :=
  polyTime_comp (g:=Emit.size) (f:=cnf) Emit.size_poly cnf_poly

theorem indices_poly : PolyTime indices :=
  polyTime_comp (g:=rangeW) (f:=clausesCount) rangeW_polyTime count_poly

theorem indices_spec (I : Instance n) :
    indices (NCLWord.encode I) =
      encodeList ((List.finRange I.problem.cnf.length).map (fun j => ones j.val)) := by
  rw [indices,clausesCount,cnf_spec,Emit.rows,Emit.size_spec,List.length_map,Emit.range_spec,
    ← Emit.range_fin,List.map_map]
  rfl

def writer (w : Word) :=
  pairWords (across writeData (fun x => x) Emit.variables w) (across writeBlock (fun x => x) indices w)

theorem writer_poly : PolyTime writer :=
  pair_poly (across_poly data_poly polyTime_id variables_poly)
    (across_poly block_poly polyTime_id indices_poly)

noncomputable def wiring (I : Instance n) :=
  pairWords (encodeList (I.problem.variables.map fun i => startWord I (.inl i)))
    (encodeList ((List.finRange I.problem.cnf.length).map (blockSpec I)))

theorem writer_spec (I : Instance n) : writer (NCLWord.encode I) = wiring I := by
  rw [writer,across,across,variables_spec,indices_spec,mapWith_spec,mapWith_spec]
  have h (j : Marked.Clauses I) : writeBlock (pairWords (NCLWord.encode I) (ones j.val)) =
      blockSpec I j := block_spec I j
  simp only [List.map_map,Function.comp_def,data_spec,h,wiring]

end FreeNet.Source.Wire
