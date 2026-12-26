import SourceEmitRead

namespace FreeNet.Source.Wire
open Complexity ConvexUnfolding Bridge Bridge.GateInit
open Bridge.Emit (ones ones_length lit key Var)
open SectionE.RegisteredPairMaps
open Bridge.SourceSpace (branch prepend)
open SingleCut

variable {n : Nat} {u v : Word → Bool}

def portKey : Port → Word
  | .x => ones 0
  | .z => ones 1
  | .u => ones 2
  | .w => ones 3
  | .c => ones 4
  | .anchor => ones 5

def edgeKey (I : Instance n) : Marked.Edges I → Word
  | .inl i => false :: key i
  | .inr (j,p) => true :: pairWords (ones j.val) (portKey p)

theorem portKey_inj : Function.Injective portKey := by
  intro i j
  cases i <;> cases j <;> decide

theorem edgeKey_inj (I : Instance n) : Function.Injective (edgeKey I) := by
  rintro (i|⟨j,p⟩) (i'|⟨j',p'⟩) h <;> simp only [edgeKey,List.cons.injEq] at h
  · rw [Emit.key_inj h.2]
  · cases h.1
  · cases h.1
  have h₁ := congrArg firstWord h.2
  have h₂ := congrArg secondWord h.2
  rw [firstWord_pair,firstWord_pair] at h₁
  rw [secondWord_pair,secondWord_pair] at h₂
  have e : j = j' := Fin.ext (by simpa [ones_length] using congrArg List.length h₁)
  rw [e,portKey_inj h₂]

def signed (I : Instance n) (e : Marked.Edges I) (v : Bool) : Word :=
  v :: edgeKey I e

noncomputable def startWord (I : Instance n) (e : Marked.Edges I) :=
  signed I e (Marked.start I e)

def agree (a b : Bool) := decide (a = b)

theorem agree_poly (hu : PolyTime (fun w => [u w])) (hv : PolyTime (fun w => [v w])) :
    PolyTime (fun w => [agree (u w) (v w)]) := bool_eq hu hv

theorem agree_eq (a b : Bool) : agree a b = if a then b else !b := by
  cases a <;> cases b <;> rfl

def writeData (w : Word) :=
  agree (state true (firstWord w) (secondWord w)) (state false (firstWord w) (secondWord w)) ::
    false :: secondWord w

def writePin (p : Port) (w : Word) :=
  agree (localBit true p w) (localBit false p w) :: true ::
    pairWords (secondWord w) (portKey p)

theorem data_poly : PolyTime writeData :=
  prepend (agree_poly (state_poly true firstWord_polyTime secondWord_polyTime)
    (state_poly false firstWord_polyTime secondWord_polyTime))
    (cat_poly (const_poly [false]) secondWord_polyTime)

theorem pin_poly (p : Port) : PolyTime (writePin p) :=
  prepend (agree_poly (local_poly true p) (local_poly false p))
    (cat_poly (const_poly [true]) (pair_poly secondWord_polyTime (const_poly _)))

theorem data_spec (I : Instance n) (i : Var n) :
    writeData (pairWords (NCLWord.encode I) (key i)) = startWord I (.inl i) := by
  rw [writeData,firstWord_pair,secondWord_pair,state_spec,state_spec,agree_eq]
  rfl

theorem packet_fst (I : Instance n) (j : Marked.Clauses I) :
    firstWord (packet I j) = NCLWord.encode I := firstWord_pair _ _

theorem packet_snd (I : Instance n) (j : Marked.Clauses I) :
    secondWord (packet I j) = ones j.val := secondWord_pair _ _

theorem pin_spec (I : Instance n) (j : Marked.Clauses I) (p : Port) :
    writePin p (packet I j) = startWord I (pin j p) := by
  rw [writePin,local_spec,local_spec,packet_snd,agree_eq]
  rfl

inductive Ref
  | lit (i : Tag)
  | aux (p : Port) (raw : Bool)

def writeRef (w : Word) : Ref → Word
  | .lit i => agree (state true (firstWord w) (inp i w).tail) ((inp i w).headD false) ::
      false :: (inp i w).tail
  | .aux p raw => agree (localBit true p w) raw :: true ::
      pairWords (secondWord w) (portKey p)

theorem ref_poly (r : Ref) : PolyTime (fun w => writeRef w r) := by
  cases r with
  | lit i =>
    exact prepend (agree_poly (state_poly true firstWord_polyTime (Emit.tail_poly (inp_poly i)))
      (Emit.head_poly (inp_poly i))) (cat_poly (const_poly [false]) (Emit.tail_poly (inp_poly i)))
  | aux p raw =>
    exact prepend (agree_poly (local_poly true p) (const_poly [raw]))
      (cat_poly (const_poly [true]) (pair_poly secondWord_polyTime (const_poly _)))

noncomputable def refSpec (I : Instance n) (j : Marked.Clauses I) : Ref → Word
  | .lit i =>
    let l := Marked.table I j i
    signed I (.inl l.1) (if I.final l.1 then l.2 else !l.2)
  | .aux p raw =>
    signed I (pin j p) (if encode (Marked.table I) I.final (pin j p) then raw else !raw)

theorem ref_spec (I : Instance n) (j : Marked.Clauses I) :
    writeRef (packet I j) = refSpec I j := by
  funext r
  cases r with
  | lit i =>
    rw [writeRef,inp_spec,packet_fst,lit,List.tail_cons,List.headD_cons,state_spec,agree_eq]
    rfl
  | aux p raw =>
    rw [writeRef,local_spec,packet_snd,agree_eq]
    rfl

end FreeNet.Source.Wire
