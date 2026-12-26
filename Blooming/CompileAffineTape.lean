import CompileLocal

namespace FiniteDrawing.Compile.Serial
open Complexity ConvexUnfolding Bridge.GateInit
open SectionE.RegisteredPairMaps
variable {V : Type} {m n : ℕ} (e : V ≃ Fin m) {f g : Word → Word}

def coefficients : {k : ℕ} → (Fin k → Word) → Word
  | 0, _ => []
  | k+1, a => pairWords (a 0) (coefficients (fun i : Fin k => a i.succ))

def coefficient : ℕ → Word → Word
  | 0,w => firstWord w
  | j+1,w => coefficient j (secondWord w)

theorem coefficients_poly {a : Word → Fin n → Word} (h : ∀ i, PolyTime (fun w => a w i)) :
    PolyTime (fun w => coefficients (a w)) := by
  induction n with
  | zero => exact const_poly []
  | succ k ih =>
    exact pair_poly (h 0) (ih (a := fun w (i : Fin k) => a w i.succ) (fun i => h i.succ))

theorem coefficient_poly (j : ℕ) : PolyTime (coefficient j) := by
  induction j with
  | zero => exact firstWord_polyTime
  | succ k ih => exact ih.comp secondWord_polyTime

theorem coefficient_ok (a : Fin n → Word) (i : Fin n) :
    coefficient i.val (coefficients a) = a i := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ k ih =>
    induction i using Fin.cases with
    | zero => exact firstWord_pair _ _
    | succ j =>
      rw [Fin.val_succ,coefficient,coefficients,secondWord_pair]
      exact ih _ j

def affineWord (base : Word) (cf : Fin n → Word) := pairWords base (coefficients cf)
def affine (a : Line V n) := affineWord (term e a.base) (fun i => term e (a.cf i))

theorem affineWord_poly {cf : Word → Fin n → Word} (b : PolyTime f)
    (h : ∀ i, PolyTime (fun w => cf w i)) :
    PolyTime (fun w => affineWord (f w) (cf w)) := pair_poly b (coefficients_poly h)
theorem affineWord_ok (a : Poly V) (c : Fin n → Poly V) :
    affineWord (term e a) (fun i => term e (c i)) = affine e (⟨a,c⟩ : Line V n) := rfl

def baseWord (a : Word) := firstWord a
def cfWord (i : Fin n) (a : Word) := coefficient i.val (secondWord a)
def leadWord (a : Word) := firstWord (secondWord a)
def tailWord (a : Word) := pairWords (firstWord a) (secondWord (secondWord a))

theorem baseWord_poly : PolyTime baseWord := firstWord_polyTime
theorem cfWord_poly (i : Fin n) : PolyTime (cfWord i) :=
  (coefficient_poly i.val).comp secondWord_polyTime
theorem leadWord_poly : PolyTime leadWord := firstWord_polyTime.comp secondWord_polyTime
theorem tailWord_poly : PolyTime tailWord :=
  pair_poly firstWord_polyTime (secondWord_polyTime.comp secondWord_polyTime)

theorem baseWord_ok (a : Line V n) : baseWord (affine e a) = term e a.base :=
  firstWord_pair _ _
theorem cfWord_ok (i : Fin n) (a : Line V n) :
    cfWord i (affine e a) = term e (a.cf i) := by
  rw [cfWord,affine,affineWord,secondWord_pair,coefficient_ok]
theorem leadWord_ok (a : Line V (n+1)) : leadWord (affine e a) = term e a.lead :=
  cfWord_ok e 0 a
theorem tailWord_ok (a : Line V (n+1)) : tailWord (affine e a) = affine e a.tail := by
  rw [tailWord,affine,affineWord,firstWord_pair,secondWord_pair,coefficients,secondWord_pair]
  rfl

def constWord (n : ℕ) (p : Word) :=
  affineWord p (fun _ : Fin n => one 0 (integerBits (token 0)))
def slotWord (i : Fin n) :=
  affineWord (one 0 (integerBits (token 0)))
    (fun j => one 0 (integerBits (token (if i = j then 1 else 0))))

theorem constWord_poly (n : ℕ) : PolyTime (constWord n) := pair_poly polyTime_id (const_poly _)
theorem slotWord_poly (i : Fin n) : PolyTime (fun _ => slotWord i) := const_poly _
theorem constWord_ok (n : ℕ) (a : Poly V) :
    constWord n (term e a) = affine e (Line.const a : Line V n) := by
  simp only [constWord,lit e,affine,Line.const]
theorem slotWord_ok (i : Fin n) : slotWord i = affine e (Line.slot i) := by
  simp only [slotWord,lit e,affine,Line.slot]

def scaleWord (n : ℕ) (a b : Word) :=
  affineWord (two 3 a (baseWord b)) (fun i : Fin n => two 3 a (cfWord i b))
def addWord (n : ℕ) (a b : Word) :=
  affineWord (two 2 (baseWord a) (baseWord b))
    (fun i : Fin n => two 2 (cfWord i a) (cfWord i b))
def oppWord (n : ℕ) (a : Word) := scaleWord n (one 0 (integerBits (token (-1)))) a
def subWord (n : ℕ) (a b : Word) := addWord n a (oppWord n b)

theorem scaleWord_poly (n : ℕ) (a : PolyTime f) (b : PolyTime g) :
    PolyTime (fun w => scaleWord n (f w) (g w)) := by
  unfold scaleWord
  exact affineWord_poly (two_poly 3 a (baseWord_poly.comp b))
    (fun i => two_poly 3 a ((cfWord_poly i).comp b))
theorem addWord_poly (n : ℕ) (a : PolyTime f) (b : PolyTime g) :
    PolyTime (fun w => addWord n (f w) (g w)) := by
  unfold addWord
  exact affineWord_poly (two_poly 2 (baseWord_poly.comp a) (baseWord_poly.comp b))
    (fun i => two_poly 2 ((cfWord_poly i).comp a) ((cfWord_poly i).comp b))
theorem oppWord_poly (n : ℕ) : PolyTime (oppWord n) :=
  scaleWord_poly n (const_poly _) polyTime_id
theorem subWord_poly (n : ℕ) (a : PolyTime f) (b : PolyTime g) :
    PolyTime (fun w => subWord n (f w) (g w)) :=
  addWord_poly n a ((oppWord_poly n).comp b)

theorem scaleWord_ok (a : Poly V) (b : Line V n) :
    scaleWord n (term e a) (affine e b) = affine e (b.times a) := by
  simp only [scaleWord,baseWord_ok,cfWord_ok,prod]
  rfl
theorem addWord_ok (a b : Line V n) :
    addWord n (affine e a) (affine e b) = affine e (a.add b) := by
  simp only [addWord,baseWord_ok,cfWord_ok,plus]
  rfl
theorem oppWord_ok (a : Line V n) :
    oppWord n (affine e a) = affine e a.opp := by
  rw [oppWord,lit e,scaleWord_ok]
  rfl
theorem subWord_ok (a b : Line V n) :
    subWord n (affine e a) (affine e b) = affine e (a.sub b) := by
  rw [subWord,oppWord_ok,addWord_ok]
  rfl

def minorWord (n : ℕ) (p q : Word) :=
  subWord n (scaleWord n (leadWord p) (tailWord q)) (scaleWord n (leadWord q) (tailWord p))
def goalNextWord (n : ℕ) (a b c d : Word) :=
  scaleWord n a (subWord n (scaleWord n a d) (scaleWord n b c))
def rowNextWord (a b c d : Word) :=
  two 3 a (sub (two 3 a d) (two 3 b c))

variable {u v : Word → Word}
theorem minorWord_poly (n : ℕ) (p : PolyTime f) (q : PolyTime g) :
    PolyTime (fun w => minorWord n (f w) (g w)) :=
  subWord_poly n (scaleWord_poly n (leadWord_poly.comp p) (tailWord_poly.comp q))
    (scaleWord_poly n (leadWord_poly.comp q) (tailWord_poly.comp p))
theorem goalNextWord_poly (n : ℕ)
    (a : PolyTime f) (b : PolyTime g) (c : PolyTime u) (d : PolyTime v) :
    PolyTime (fun w => goalNextWord n (f w) (g w) (u w) (v w)) :=
  scaleWord_poly n a (subWord_poly n (scaleWord_poly n a d) (scaleWord_poly n b c))
theorem rowNextWord_poly (a : PolyTime f) (b : PolyTime g) (c : PolyTime u) (d : PolyTime v) :
    PolyTime (fun w => rowNextWord (f w) (g w) (u w) (v w)) :=
  two_poly 3 a (sub_poly (two_poly 3 a d) (two_poly 3 b c))

theorem minorWord_ok (p q : Line V (n+1)) :
    minorWord n (affine e p) (affine e q) = affine e (minor p q) := by
  simp only [minorWord,leadWord_ok,tailWord_ok,scaleWord_ok,subWord_ok,minor]
theorem goalNextWord_ok (a b : Poly V) (c d : Line V n) :
    goalNextWord n (term e a) (term e b) (affine e c) (affine e d) =
      affine e (goalNext a b c d) := by
  simp only [goalNextWord,scaleWord_ok,subWord_ok,goalNext]
theorem rowNextWord_ok (a b c d : Poly V) :
    rowNextWord (term e a) (term e b) (term e c) (term e d) = term e (rowNext a b c d) := by
  simp only [rowNextWord,prod,sub_ok,rowNext]

#print axioms minorWord_poly
#print axioms minorWord_ok
#print axioms goalNextWord_poly
#print axioms goalNextWord_ok
#print axioms rowNextWord_poly
#print axioms rowNextWord_ok
#print axioms affineWord_poly
#print axioms cfWord_ok
#print axioms tailWord_ok
end FiniteDrawing.Compile.Serial
