import BitPhysical

namespace FreeNet.Physical
open Complexity ConvexUnfolding SectionE.RegisteredPairMaps

def readPair {α β : Type} (f : Word → Option α) (g : Word → Option β) (w : Word) :
    Option (α × β) := do
  let a ← f (firstWord w)
  let b ← g (secondWord w)
  return (a,b)

theorem readPair_ok {α β : Type} {f : Word → Option α} {g : Word → Option β}
    {a : α} {b : β} {u v : Word} (h : f u = some a) (k : g v = some b) :
    readPair f g (pairWords u v) = some (a,b) := by
  simp [readPair,h,k]

def verify {α : Type} (print : α → Word) (parse : Word → Option α) (w : Word) : Option α := do
  let x ← parse w
  if print x = w then some x else none

theorem verify_iff {α : Type} {print : α → Word} {parse : Word → Option α}
    (h : ∀ x, parse (print x) = some x) (w : Word) (x : α) :
    verify print parse w = some x ↔ print x = w := by
  constructor
  · unfold verify
    cases e : parse w with
    | none => simp
    | some y =>
      by_cases t : print y = w
      · simp [t]
        rintro rfl
        exact t
      · simp [t]
  · rintro rfl
    simp [verify,h]

namespace Formula

def parse : ℕ → Word → Option Formula
  | 0, _ => none
  | _+1, false :: s :: w => some (.literal s (firstWord w) (secondWord w))
  | n+1, true :: a :: b :: c :: w =>
      (readPair (parse n) (parse n) w).map fun p => .node (a,b,c) p.1 p.2
  | _+1, _ => none

theorem parse_code (f : Formula) {n : ℕ} (h : f.code.length ≤ n) :
    parse n f.code = some f := by
  induction f generalizing n with
  | literal s a b =>
    cases n with
    | zero => simp [code] at h
    | succ n => simp [code,parse]
  | node o a b ha hb =>
    simp only [code,List.length_cons,pairWords_length] at h
    cases n with
    | zero => omega
    | succ n =>
      have g := readPair_ok (ha (n:=n) (by omega)) (hb (n:=n) (by omega))
      simp only [code,parse,g]
      rfl

def decode := verify code (fun w => parse w.length w)

theorem decode_iff (w : Word) (f : Formula) : decode w = some f ↔ f.code = w :=
  verify_iff (print := code) (parse := fun s => parse s.length s)
    (fun f => parse_code f le_rfl) w f

theorem round_trip (f : Formula) : decode f.code = some f :=
  (decode_iff _ _).mpr rfl

end Formula

theorem enc_iff {t d : ℕ} {x : ℝ} :
    Enc t d x ↔ ∃ w : Word, w.length ≤ budget t d ∧
      ∃ f, Formula.decode w = some f ∧ f.eval = x ∧ f.depth ≤ d := by
  constructor
  · rintro ⟨f,rfl,k,l⟩
    exact ⟨f.code,l,f,Formula.round_trip _,rfl,k⟩
  · rintro ⟨w,l,f,h,e,k⟩
    exact ⟨f,e,k,by rw [(Formula.decode_iff _ _).mp h]; exact l⟩

#print axioms Formula.decode_iff
#print axioms enc_iff
end FreeNet.Physical
