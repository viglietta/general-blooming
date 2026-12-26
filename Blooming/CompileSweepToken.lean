import CompileUndecorate
import CompileAffineTape
import CompileStream

namespace FiniteDrawing.Compile.Serial
open Complexity Bridge.GateInit Sweep
variable {A V : Type} {m n : ℕ} (e : V ≃ Fin m)

def streamChoose (v p q : Word) :=
  streamEither (streamBoth v p) (streamBoth (streamNeg v) q)
theorem streamChoose_poly {f g h : Word → Word} (a : PolyTime f) (b : PolyTime g)
    (c : PolyTime h) : PolyTime (fun w => streamChoose (f w) (g w) (h w)) :=
  streamEither_poly (streamBoth_poly a b) (streamBoth_poly (streamNeg_poly a) c)
theorem streamChoose_ok (c : A → Word) (v p q : Test A) :
    streamChoose (stream c v) (stream c p) (stream c q) = stream c (Test.choose v p q) := by
  rw [streamChoose,streamNeg_ok,streamBoth_ok,streamBoth_ok,streamEither_ok]
  rfl

def leftWord (n : ℕ) (j : Word) (b : Bool) :=
  streamChoose (streamAtom (constWord n (leadWord j)) true) (streamAtom (tailWord j) b)
    (streamAtom (constWord n (two 3 (one 0 (integerBits (token (-1)))) (leadWord j))) b)
def pivotWord (n : ℕ) (i j : Word) (b : Bool) :=
  streamAtom (scaleWord n (leadWord i) (minorWord n i j)) b
def rightWord (n : ℕ) (i j : Word) (b : Bool) :=
  streamChoose (streamAtom (minorWord n i j) true)
    (streamAtom (constWord n (leadWord j)) b) (pivotWord n i j b)
def guardWord (n : ℕ) (i : Word) :=
  streamNeg (streamAtom (constWord n (leadWord i)) true)

theorem leftWord_poly (n : ℕ) (b : Bool) : PolyTime (fun j => leftWord n j b) :=
  streamChoose_poly (streamAtom_poly true ((constWord_poly n).comp leadWord_poly))
    (streamAtom_poly b tailWord_poly)
    (streamAtom_poly b ((constWord_poly n).comp (two_poly 3 (const_poly _) leadWord_poly)))
theorem pivotWord_poly (n : ℕ) (b : Bool) {f g : Word → Word} (a : PolyTime f) (c : PolyTime g) :
    PolyTime (fun w => pivotWord n (f w) (g w) b) :=
  streamAtom_poly b (scaleWord_poly n (leadWord_poly.comp a) (minorWord_poly n a c))
theorem rightWord_poly (n : ℕ) (b : Bool) {f g : Word → Word} (a : PolyTime f) (c : PolyTime g) :
    PolyTime (fun w => rightWord n (f w) (g w) b) :=
  streamChoose_poly (streamAtom_poly true (minorWord_poly n a c))
    (streamAtom_poly b ((constWord_poly n).comp (leadWord_poly.comp c))) (pivotWord_poly n b a c)
theorem guardWord_poly (n : ℕ) : PolyTime (guardWord n) :=
  streamNeg_poly (streamAtom_poly true ((constWord_poly n).comp leadWord_poly))

theorem leftWord_ok (j : Line V (n+1)) (b : Bool) :
    leftWord n (affine e j) b = stream (affine e) (leftTest j b) := by
  simp only [leftWord,leadWord_ok,tailWord_ok,lit e,prod,constWord_ok,
    streamAtom_ok (affine e),streamChoose_ok]
  rfl
theorem pivotWord_ok (i j : Line V (n+1)) (b : Bool) :
    pivotWord n (affine e i) (affine e j) b = stream (affine e) (pivotTest i j b) := by
  rw [pivotWord,leadWord_ok,minorWord_ok,scaleWord_ok,streamAtom_ok (affine e)]
  rfl
theorem rightWord_ok (i j : Line V (n+1)) (b : Bool) :
    rightWord n (affine e i) (affine e j) b = stream (affine e) (rightTest i j b) := by
  simp only [rightWord,minorWord_ok,leadWord_ok,constWord_ok,pivotWord_ok,
    streamAtom_ok (affine e),streamChoose_ok]
  rfl
theorem guardWord_ok (i : Line V (n+1)) :
    guardWord n (affine e i) = stream (affine e) (.neg (.atom (Line.const (n:=n) i.lead) true)) := by
  rw [guardWord,leadWord_ok,constWord_ok,streamAtom_ok (affine e),streamNeg_ok]

#print axioms leftWord_ok
#print axioms pivotWord_ok
#print axioms rightWord_ok
#print axioms guardWord_ok
#print axioms leftWord_poly
#print axioms pivotWord_poly
#print axioms rightWord_poly
#print axioms guardWord_poly
end FiniteDrawing.Compile.Serial
