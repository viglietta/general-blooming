import CompileScan
namespace FiniteDrawing.Compile.Scan
open Complexity ConvexUnfolding Bridge.GateInit Bridge.Emit Bridge.SourceSpace
open SectionE.RegisteredPairMaps SectionF.RegisteredIteration
open SectionF.RegisteredListFold (encodeList pairWords_ne_nil)
open FreeNet.Physical

inductive Parses : List Word → ℕ → Prop
  | nil : Parses [] 0
  | cons (f : Formula) {l : List Word} {n : ℕ} :
      Parses l n → Parses (f.code :: l) (Register.count f + n)

theorem parses_cons {w : Word} {ws : List Word} {n : ℕ} (p : Parses (w::ws) n) :
    ∃ f : Formula, ∃ m, f.code = w ∧ n = Register.count f + m ∧ Parses ws m := by
  cases p with
  | cons f h => exact ⟨f,_,rfl,rfl,h⟩

theorem parses_nil {n} (h : Parses [] n) : n = 0 := by cases h; rfl

def pending (w : Word) (l : List Word) :=
  if w.headD false then left w :: right w :: l else l

theorem pending_code (w : Word) (l : List Word) :
    next w (encodeList l) = encodeList (pending w l) := by
  unfold next pending
  split <;> rfl

theorem decompose (w : Word) (l : List Word) (n : ℕ) :
    Parses (w::l) n ↔ good w = true ∧ ∃ m, Parses (pending w l) m ∧ n = m+1 := by
  constructor
  · intro p
    obtain ⟨f,r,rfl,rfl,z⟩ := parses_cons p
    cases f with
    | literal s a b =>
      have g : good (Formula.literal s a b).code = true := by
        simp [good,tag,data,op,left,right,Formula.code,List.headD]
      exact ⟨g,r,z,by rw [Register.count]; omega⟩
    | node k a b =>
      have g : good (Formula.node k a b).code = true := by
        simp [good,tag,data,op,left,right,Formula.code,List.headD]
      have e : pending (Formula.node k a b).code l = a.code :: b.code :: l := by
        simp [pending,data,left,right,Formula.code,List.headD]
      rw [e]
      exact ⟨g,_,.cons a (.cons b z),by rw [Register.count]; omega⟩
  rintro ⟨g,m,t,rfl⟩
  have e := good_eq g
  unfold pending at t
  unfold tag at e
  split at t
  next h =>
    rw [ite_eq_left h] at e
    obtain ⟨a,k,ha,am,rst⟩ := parses_cons t
    obtain ⟨b,j,hb,bm,tail⟩ := parses_cons rst
    have eq : (Formula.node (op w) a b).code = w := by rw [Formula.code,ha,hb]; exact e.symm
    have u := Parses.cons (.node (op w) a b) tail
    rw [eq,Register.count,show 1 + Register.count a + Register.count b + j = m+1 by omega] at u
    exact u
  next h =>
    rw [ite_eq_right h] at e
    have eq : (Formula.literal (op w).1 (left w) (right w)).code = w := e.symm
    have u := Parses.cons (.literal (op w).1 (left w) (right w)) t
    rwa [eq,Register.count,Nat.add_comm 1] at u

theorem state_inj {c d : ℕ} {ws : List Word} :
    state c ws = state d [] ↔ ws = [] ∧ c = d := by
  constructor
  · intro h
    obtain ⟨u,v⟩ := Formula.pair_inj h
    have e : c = d := by simpa using congrArg List.length u
    refine ⟨?_,e⟩
    cases ws with
    | nil => rfl
    | cons a l => exact False.elim (pairWords_ne_nil _ _ v)
  · rintro ⟨rfl,rfl⟩; rfl

theorem run_iff (k c d : ℕ) (ws : List Word) :
    iter step k (state c ws) = state d [] ↔
      ∃ m, Parses ws m ∧ d = c+m ∧ m ≤ k := by
  induction k generalizing c ws with
  | zero =>
    rw [iter_zero,state_inj]
    constructor
    · rintro ⟨rfl,rfl⟩; exact ⟨0,.nil,rfl,le_rfl⟩
    rintro ⟨m,t,rfl,h⟩
    cases ws with
    | nil => exact ⟨rfl,by omega⟩
    | cons w l =>
      obtain ⟨_,j,_,e⟩ := (decompose _ _ _).mp t
      omega
  | succ k ih =>
    cases ws with
    | nil =>
      rw [scan_nil,state_inj]
      constructor
      · rintro ⟨_,rfl⟩; exact ⟨0,.nil,rfl,Nat.zero_le _⟩
      rintro ⟨m,t,rfl,_⟩
      rw [parses_nil t]
      exact ⟨rfl,rfl⟩
    | cons w l =>
      rw [iter_succ,step_cons,tick]
      split
      next h =>
        rw [pending_code,show true :: ones c = ones (c+1) by simp [ones,List.replicate_succ]]
        rw [← state,ih]
        constructor
        · rintro ⟨m,t,u,v⟩
          exact ⟨m+1,(decompose _ _ _).mpr ⟨h,m,t,rfl⟩,by omega,by omega⟩
        rintro ⟨m,t,u,v⟩
        obtain ⟨_,j,hj,eq⟩ := (decompose _ _ _).mp t
        exact ⟨j,hj,by omega,by omega⟩
      next h =>
        rw [scan_bad]
        constructor
        · intro g
          exact False.elim (pairWords_ne_nil _ _ g.symm)
        rintro ⟨m,t,_⟩
        exact False.elim (h ((decompose _ _ _).mp t).1)

theorem scan_iff (w : Word) (n : ℕ) :
    scan w = state n [] ↔ ∃ f : Formula, f.code = w ∧ Register.count f = n := by
  rw [scan,run_iff]
  constructor
  · rintro ⟨m,p,rfl,_⟩
    obtain ⟨f,k,eq,mk,h⟩ := parses_cons p
    exact ⟨f,eq,by rw [mk,parses_nil h]; omega⟩
  rintro ⟨f,rfl,rfl⟩
  exact ⟨_,.cons f .nil,by omega,by simpa using Register.linear f⟩

def size (w : Word) := firstWord (scan w)
def valid (w : Word) := [decide (scan w = state (size w).length [])]
theorem size_poly : PolyTime size := fp scan_poly
theorem valid_poly : PolyTime valid :=
  eq_poly scan_poly (pair_poly (repeat_poly true size_poly) (const_poly []))

theorem size_ok (f : Formula) : size f.code = ones (Register.count f) := by
  rw [size,(scan_iff _ _).mpr ⟨f,rfl,rfl⟩,state,firstWord_pair]

theorem valid_ok (w : Word) : (valid w).headD false = true ↔ ∃ f : Formula, f.code = w := by
  change decide (scan w = state (size w).length []) = true ↔ _
  rw [decide_eq_true_eq,scan_iff]
  constructor
  · rintro ⟨f,e,_⟩; exact ⟨f,e⟩
  rintro ⟨f,rfl⟩
  exact ⟨f,rfl,by rw [size_ok,ones_length]⟩

#print axioms run_iff
#print axioms size_ok
#print axioms valid_poly
#print axioms valid_ok
end FiniteDrawing.Compile.Scan
