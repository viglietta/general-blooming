import SolverTriangularSerialSource

noncomputable section
namespace FreeNet.Distributed.Twelve.ShellScale.Code.Serial
open Complexity Bridge.GateInit Bridge.Emit
open FiniteDrawing.Compile.Serial (Computes)
open ConvexUnfolding.SectionF.RegisteredListFold (encodeList)
open scoped Classical
set_option maxHeartbeats 350000
set_option synthInstance.maxSize 512

open ConvexUnfolding.SectionE.RegisteredPairMaps
open Source Source.Wire SingleCut Bridge SaddleMount

abbrev SignedBand := Option (Bool × Band)

def contact {E V : Type} (G : Network E V) (i : E) (j : V) : SignedBand :=
  ((G.gate j).band i).map fun B => (G.pos j i,B)

def check (i u : Word) (B : Band) (d : SignedBand) : SignedBand :=
  if i = u.tail then some (u.headD false,B) else d

def bothLo : Band := ⟨-4,0,by norm_num⟩
def bothHi : Band := ⟨0,4,by norm_num⟩
def anyLo : Band := ⟨-4,-1,by norm_num⟩
def anyMid : Band := ⟨-1,1,by norm_num⟩
def anyHi : Band := ⟨1,4,by norm_num⟩

def probe (i g : Word) : SignedBand :=
  let v := g.tail.tail
  let a := firstWord v
  let b := firstWord (secondWord v)
  let c := firstWord (secondWord (secondWord v))
  if g.headD false then
    if g.tail.headD false then
      check i a anyLo (check i b anyMid (check i c anyHi none))
    else check i a bothLo (check i b bothHi (check i c bothHi none))
  else if g.tail.headD false then check i v full none else none

private theorem check_eq {n} (I : Instance n) (u : Marked.Edges I → Bool)
    (i j : Marked.Edges I) (B : Band) (d : SignedBand) :
    check (edgeKey I i) (signed I j (u j)) B d =
      if i = j then some (u i,B) else d := by
  by_cases e : i = j <;> simp [check,signed,(edgeKey_inj I).eq_iff,e]

theorem probe_eq {n} (I : Instance n) (i : Marked.Edges I) (j : Marked.Gates I) :
    probe (code i) (gateSpec I j.1 j.2) = contact (Marked.net I) i j := by
  rw [edge_code]
  unfold gateSpec contact
  change probe _ (encodeGate (fun k => signed I k ((Marked.net I).pos j k))
      ((Marked.net I).gate j)) = _
  cases (Marked.net I).gate j <;>
    simp only [encodeGate,probe,encodeList,List.headD_cons,List.tail_cons,ite_true,
      Bool.false_eq_true,ite_false,firstWord_pair,secondWord_pair,check_eq,Gate.band]
  all_goals try rfl
  all_goals split_ifs <;> first | rfl | grind

#print axioms probe_eq
end FreeNet.Distributed.Twelve.ShellScale.Code.Serial
