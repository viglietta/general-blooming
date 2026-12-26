import CompileRows
import SourceSpaceRead

namespace FiniteDrawing.Compile.ListCheck
open Binary Complexity ConvexUnfolding Bridge.GateInit
open Bridge.SourceSpace (both branch)
open Bridge.Emit (head_poly)
open SectionE.RegisteredPairMaps SectionF.RegisteredIteration
open FreeNet.Physical (Formula)
open FreeNet.Physical.Drawing (decodeFile)

variable {α β : Type} {f : α → Word} {g : β → Word} {u v : Word → Word}

def Parses (u : Word → Word) (f : α → Word) : Prop :=
  ∀ w, (u w).headD false = true ↔ ∃ a, f a = w

def framed (w : Word) := decide (w = pairWords (firstWord w) (secondWord w))

theorem framed_poly : PolyTime (fun w => [framed w]) :=
  eq_poly polyTime_id (pair_poly firstWord_polyTime secondWord_polyTime)

def paired (u v : Word → Word) (w : Word) : Word :=
  [framed w && (u (firstWord w)).headD false && (v (secondWord w)).headD false]

theorem paired_poly (hu : PolyTime u) (hv : PolyTime v) : PolyTime (paired u v) :=
  both (both framed_poly (head_poly (hu.comp firstWord_polyTime)))
    (head_poly (hv.comp secondWord_polyTime))

theorem paired_ok (hu : Parses u f) (hv : Parses v g) :
    Parses (paired u v) (fun p : α × β => pairWords (f p.1) (g p.2)) := by
  intro w
  change framed w && (u (firstWord w)).headD false && (v (secondWord w)).headD false = true ↔ _
  simp only [Bool.and_eq_true,framed,decide_eq_true_eq,hu _,hv _]
  constructor
  · rintro ⟨⟨e,⟨a,ha⟩⟩,⟨b,hb⟩⟩
    exact ⟨(a,b),(congrArg₂ pairWords ha hb).trans e.symm⟩
  · rintro ⟨⟨a,b⟩,rfl⟩
    simp only [firstWord_pair,secondWord_pair]
    exact ⟨⟨trivial,a,rfl⟩,b,rfl⟩

def step (u : Word → Word) (w : Word) : Word :=
  if framed w && (u (firstWord w)).headD false then secondWord w else w

theorem step_poly (hu : PolyTime u) : PolyTime (step u) :=
  branch (both framed_poly (head_poly (hu.comp firstWord_polyTime)))
    secondWord_polyTime polyTime_id

theorem step_bound (u : Word → Word) (w : Word) : (step u w).length ≤ w.length := by
  unfold step
  split
  · rename_i h
    have e := congrArg List.length (of_decide_eq_true (Bool.and_eq_true_iff.mp h).1)
    rw [pairWords_length] at e
    omega
  · exact le_rfl

theorem step_nil (u : Word → Word) : step u [] = [] :=
  List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero (step_bound u []))

theorem step_cons (hu : Parses u f) (a : α) (tail : Word) :
    step u (pairWords (f a) tail) = tail := by
  have e := (hu (f a)).mpr ⟨a,rfl⟩
  rw [step,framed,firstWord_pair,secondWord_pair,e]
  simp

theorem step_back (hu : Parses u f) {w : Word}
    (h : ∃ l, pack f l = step u w) : ∃ l, pack f l = w := by
  unfold step at h
  split at h
  · rename_i h'
    obtain ⟨fr,ok⟩ := Bool.and_eq_true_iff.mp h'
    obtain ⟨a,ha⟩ := (hu _).mp ok
    obtain ⟨l,hl⟩ := h
    exact ⟨a::l,(congrArg₂ pairWords ha hl).trans (of_decide_eq_true fr).symm⟩
  · exact h

theorem sound (hu : Parses u f) {w : Word} {n : ℕ} (h : iter (step u) n w = []) :
    ∃ l, pack f l = w := by
  induction n generalizing w with
  | zero => exact ⟨[],h.symm⟩
  | succ n ih => exact step_back hu (ih (w:=step u w) h)

theorem complete (hu : Parses u f) (l : List α) {n : ℕ} (hn : (pack f l).length ≤ n) :
    iter (step u) n (pack f l) = [] := by
  induction l generalizing n with
  | nil =>
    change iter (step u) n [] = []
    clear hn
    induction n with
    | zero => rfl
    | succ n ih => rw [iter_succ,step_nil,ih]
  | cons a l ih =>
    change (pairWords (f a) (pack f l)).length ≤ n at hn
    rw [pairWords_length] at hn
    cases n with
    | zero => omega
    | succ n =>
      change iter (step u) (n+1) (pairWords (f a) (pack f l)) = []
      rw [iter_succ,step_cons hu]
      exact ih (by omega)

def many (u : Word → Word) (w : Word) : Word := [decide (iter (step u) w.length w = [])]

theorem many_poly (hu : PolyTime u) : PolyTime (many u) :=
  eq_poly (iterateWith_polyTime _ _ _
    (iterateWord_polyTime_of_nonexpanding _ (step_poly hu) (step_bound u))
    polyTime_id polyTime_id) (const_poly [])

theorem many_ok (hu : Parses u f) : Parses (many u) (pack f) := by
  intro w
  change decide (iter (step u) w.length w = []) = true ↔ _
  rw [decide_eq_true_eq]
  exact ⟨sound hu,fun ⟨l,e⟩ => by subst w; exact complete hu l le_rfl⟩

def vector (valid : Word → Word) := paired valid (paired valid valid)
def check (valid : Word → Word) := many (many (paired (vector valid) (vector valid)))

theorem check_poly (hu : PolyTime u) : PolyTime (check u) := by
  have p : PolyTime (vector u) := paired_poly hu (paired_poly hu hu)
  exact many_poly (many_poly (paired_poly p p))

theorem check_ok (hu : Parses u Formula.code) (w : Word) :
    (check u w).headD false = (decodeFile w).isSome := by
  have p : Parses (vector u) encodeVec := paired_ok hu (paired_ok hu hu)
  have q : Parses (check u) Binary.code := many_ok (many_ok (paired_ok p p))
  apply Bool.eq_iff_iff.mpr
  rw [q w,Option.isSome_iff_exists]
  exact exists_congr fun x => (FreeNet.Physical.Drawing.decode_iff w x).symm

#print axioms check_poly
#print axioms check_ok
end FiniteDrawing.Compile.ListCheck
