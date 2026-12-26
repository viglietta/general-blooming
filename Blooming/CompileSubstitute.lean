import CompileStream
import CompileContext

namespace FiniteDrawing.Compile.Serial
open Complexity ConvexUnfolding Bridge.GateInit
open Bridge.Emit (ones concat concat_spec concat_poly range_spec)
open SectionE.RegisteredPairMaps
open SectionF.RegisteredListFold (encodeList)
open SectionI.Reg (rangeW rangeW_polyTime)
open Sweep
open Bridge.Emit (tail_poly)

def substituteToken (t f : Word → Word) (w : Word) :=
  let z := secondWord w
  let a := pairWords (firstWord w) z.tail.tail
  if z.headD false then (if z.tail.headD false then t a else f a)
  else pairWords z []

theorem substituteToken_poly {t f : Word → Word} (u : PolyTime t) (v : PolyTime f) :
    PolyTime (substituteToken t f) := by
  have a := pair_poly firstWord_polyTime (tail_poly (tail_poly secondWord_polyTime))
  exact cond_poly secondWord_polyTime
    (cond_poly (tail_poly secondWord_polyTime) (u.comp a) (v.comp a))
    (pair_poly secondWord_polyTime (const_poly []))

theorem substituteToken_ok {A B : Type} (c : A → Word) (d : B → Word)
    (u : A → Bool → Test B) (s : Word) (t f : Word → Word)
    (ht : ∀ i, t (pairWords s (c i)) = stream d (u i true))
    (hf : ∀ i, f (pairWords s (c i)) = stream d (u i false)) (p : Test A) :
    (tokens c p).flatMap (fun x => substituteToken t f (pairWords s x)) =
      stream d (Test.subst u p) := by
  let read := fun x => substituteToken t f (pairWords s x)
  have raw_ok (w) : read (raw w) = encodeList [raw w] := by
    simp only [read,substituteToken,firstWord_pair,secondWord_pair]
    rfl
  change (tokens c p).flatMap read = _
  induction p with
  | bot =>
    rw [Test.subst,← streamBot_ok]
    simp [tokens,raw_ok,streamBot]
  | atom a b =>
    cases b <;> simp [tokens,read,substituteToken,Test.subst,ht,hf,List.headD]
  | neg p a =>
    rw [Test.subst,← streamNeg_ok]
    simp [tokens,raw_ok,streamNeg,a]
  | both p q a b =>
    rw [Test.subst,← streamBoth_ok]
    simp [tokens,raw_ok,streamBoth,a,b]
  | either p q a b =>
    rw [Test.subst,← streamEither_ok]
    simp [tokens,raw_ok,streamEither,a,b]

namespace Computes
variable {X : Type} {A B : X → Type} {s : X → Word}
variable {c : ∀ x, A x → Word} {d : ∀ x, B x → Word} {p : ∀ x, Test (A x)}
theorem substitute (a : Computes s (fun x => stream (c x) (p x))) (u : ∀ x, A x → Bool → Test (B x))
    (t : ∀ b, Computes (extend s c) (fun y => stream (d y.1) (u y.1 y.2 b))) :
    Computes s (fun x => stream (d x) (Test.subst (u x) (p x))) := by
  obtain ⟨g,q,e⟩ := a
  obtain ⟨v,r,h⟩ := t true
  obtain ⟨z,i,k⟩ := t false
  refine ⟨_,concat_poly (substituteToken_poly r i) polyTime_id q,fun x => ?_⟩
  rw [concat_spec _ _ _ _ (tokens (c x) (p x)) (e x)]
  exact substituteToken_ok _ _ _ _ _ _ (fun j => h ⟨x,j⟩) (fun j => k ⟨x,j⟩) _

theorem disj {q : ∀ x, Test (A x)} (a : Computes s (fun x => stream (c x) (p x)))
    (b : Computes s (fun x => stream (c x) (q x))) :
    Computes s (fun x => stream (c x) (.either (p x) (q x))) :=
  (a.combine b streamEither streamEither_poly).change fun _ => streamEither_ok _ _ _
theorem conj {q : ∀ x, Test (A x)} (a : Computes s (fun x => stream (c x) (p x)))
    (b : Computes s (fun x => stream (c x) (q x))) :
    Computes s (fun x => stream (c x) (.both (p x) (q x))) :=
  (a.combine b streamBoth streamBoth_poly).change fun _ => streamBoth_ok _ _ _
theorem negate (a : Computes s (fun x => stream (c x) (p x))) :
    Computes s (fun x => stream (c x) (.neg (p x))) :=
  (a.map (streamNeg_poly polyTime_id)).change fun _ => streamNeg_ok _ _
end Computes
#print axioms Computes.substitute
end FiniteDrawing.Compile.Serial
