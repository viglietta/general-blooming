import CompileNodes

namespace FiniteDrawing.Compile.Serial
open Complexity ConvexUnfolding Bridge.GateInit Sweep
open Bridge.Emit (concat concat_spec concat_poly tail_poly)
open SectionE.RegisteredPairMaps
open SectionF.RegisteredListFold (encodeList)
open SectionI.Reg3 (encodeList_append)

variable {A V : Type} {n : ℕ} (c : A → Word)

def raw (w : Word) : Word := false :: w
def botBits : Word := LeanCanny.ETR.Formula.falsum.toData.toBits

def tokens : Test A → List Word
  | .bot => [raw botBits]
  | .atom a b => [true :: b :: c a]
  | .neg p => [raw (beginNode 3)] ++ tokens p ++ [raw [true]]
  | .both p q => [raw (beginNode 4)] ++ tokens p ++ tokens q ++ [raw [true]]
  | .either p q => [raw (beginNode 5)] ++ tokens p ++ tokens q ++ [raw [true]]

def stream (p : Test A) := encodeList (tokens c p)

def streamBot := encodeList [raw botBits]
def streamAtom (a : Word) (b : Bool) := encodeList [true :: b :: a]
def streamNeg (p : Word) :=
  encodeList [raw (beginNode 3)] ++ p ++ encodeList [raw [true]]
def streamBoth (p q : Word) :=
  encodeList [raw (beginNode 4)] ++ p ++ q ++ encodeList [raw [true]]
def streamEither (p q : Word) :=
  encodeList [raw (beginNode 5)] ++ p ++ q ++ encodeList [raw [true]]

variable {f g : Word → Word}
theorem streamBot_poly : PolyTime (fun _ : Word => streamBot) := const_poly _
theorem streamAtom_poly (b : Bool) (h : PolyTime f) :
    PolyTime (fun w => streamAtom (f w) b) :=
  pair_poly (cat_poly (const_poly [true,b]) h) (const_poly [])
theorem streamAtom_flag_poly (h : PolyTime f) (i : PolyTime g) :
    PolyTime (fun w => streamAtom (f w) ((g w).headD false)) := by
  apply polyTime_congr _ (cond_poly i (streamAtom_poly true h) (streamAtom_poly false h))
  intro w
  cases (g w).headD false <;> rfl
theorem streamNeg_poly (h : PolyTime f) : PolyTime (fun w => streamNeg (f w)) :=
  cat_poly (cat_poly (const_poly _) h) (const_poly _)
theorem streamBoth_poly (h : PolyTime f) (i : PolyTime g) :
    PolyTime (fun w => streamBoth (f w) (g w)) :=
  cat_poly (cat_poly (cat_poly (const_poly _) h) i) (const_poly _)
theorem streamEither_poly (h : PolyTime f) (i : PolyTime g) :
    PolyTime (fun w => streamEither (f w) (g w)) :=
  cat_poly (cat_poly (cat_poly (const_poly _) h) i) (const_poly _)

theorem streamBot_ok : streamBot = stream c .bot := rfl
theorem streamAtom_ok (a : A) (b : Bool) : streamAtom (c a) b = stream c (.atom a b) := rfl
theorem streamNeg_ok (p : Test A) : streamNeg (stream c p) = stream c (.neg p) := by
  simp only [streamNeg,stream,tokens,encodeList_append]
theorem streamBoth_ok (p q : Test A) :
    streamBoth (stream c p) (stream c q) = stream c (.both p q) := by
  simp only [streamBoth,stream,tokens,encodeList_append]
theorem streamEither_ok (p q : Test A) :
    streamEither (stream c p) (stream c q) = stream c (.either p q) := by
  simp only [streamEither,stream,tokens,encodeList_append]

def readTokens (f : Word → Word) :=
  concat (fun w => f (secondWord w)) (fun _ => []) (fun w => w)
theorem readTokens_poly (h : PolyTime f) : PolyTime (readTokens f) :=
  concat_poly (h.comp secondWord_polyTime) (const_poly []) polyTime_id
theorem readTokens_ok (f : Word → Word) (l : List Word) :
    readTokens f (encodeList l) = l.flatMap f := by
  rw [readTokens,concat_spec _ _ _ _ l rfl]
  simp only [secondWord_pair]

def finishToken (w : Word) :=
  if w.headD false then
    if w.tail.headD false then one 1 w.tail.tail else one 2 w.tail.tail
  else w.tail
def finishStream := readTokens finishToken
theorem finishStream_poly : PolyTime finishStream := by
  have h := tail_poly polyTime_id
  exact readTokens_poly (cond_poly polyTime_id
    (cond_poly h (one_poly 1 (tail_poly h)) (one_poly 2 (tail_poly h))) h)

theorem finishStream_ok (e : V ≃ Fin n) (p : QF V) :
    finishStream (stream (term e) p) = form e p := by
  rw [finishStream,stream,readTokens_ok]
  have r (w) : finishToken (raw w) = w := rfl
  induction p with
  | bot => simp [tokens,r,botBits,form,emitFormula]
  | atom x b =>
    rw [← atom]
    cases b <;> simp [tokens,finishToken]
  | neg p ih =>
    rw [← neg]
    simp [tokens,r,ih,one]
  | both p q a b =>
    rw [← both]
    simp [tokens,r,a,b,two]
  | either p q a b =>
    rw [← either]
    simp [tokens,r,a,b,two]

def atomToken (w : Word) :=
  if w.headD false then encodeList [w.tail.tail] else []
def atomStream := readTokens atomToken
theorem atomStream_poly : PolyTime atomStream :=
  readTokens_poly (cond_poly polyTime_id
    (pair_poly (tail_poly (tail_poly polyTime_id)) (const_poly [])) (const_poly []))

theorem atomStream_ok (p : Test A) :
    atomStream (stream c p) = encodeList ((atoms p).map c) := by
  rw [atomStream,stream,readTokens_ok]
  have r (w) : atomToken (raw w) = [] := rfl
  have a (w : Word) (b : Bool) : atomToken (true :: b :: w) = encodeList [w] := rfl
  induction p <;> simp [tokens,atoms,encodeList_append, *]
  rfl

#print axioms finishStream_poly
#print axioms finishStream_ok
#print axioms atomStream_poly
#print axioms atomStream_ok
end FiniteDrawing.Compile.Serial
