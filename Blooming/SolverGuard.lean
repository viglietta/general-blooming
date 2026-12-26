import SolverChain
import SolverProduct
import SolverDecide
import CompileOffsets

namespace Bridge.Workspace
open Complexity GateInit
open Emit (tail_poly)

namespace Guard
def start (ok : Word → Bool) (init : Word → Word) (w : Word) :=
  if ok w then true :: init w else []
def turn (step : Word → Word) (w : Word) :=
  if w.headD false then Chain.resume (step w.tail) else [true,false]

theorem start_poly {ok : Word → Bool} {init : Word → Word}
    (h : PolyTime (fun w => [ok w])) (i : PolyTime init) : PolyTime (start ok init) :=
  cond_poly h (cat_poly (const_poly [true]) i) (const_poly [])

theorem turn_poly {step : Word → Word} (h : PolyTime step) : PolyTime (turn step) := by
  have r := h.comp (tail_poly polyTime_id)
  exact cond_poly polyTime_id
    (cond_poly r r (cat_poly (const_poly [false,true]) (tail_poly r)))
    (const_poly _)

theorem resume {step : Word → Word} {x y : Word} {n : ℕ} (a : Run step n x y) :
    Run (turn step) (n+1) (true::x) y := by
  induction a with
  | done p q e =>
    refine .done (Nat.succ_le_succ p) (by omega) ?_
    simp [turn,Chain.resume,e,List.headD]
  | next p e _ ih =>
    refine .next (Nat.succ_le_succ p) ?_ ih
    simp [turn,Chain.resume,e,List.headD]

theorem reject (step : Word → Word) (n : ℕ) : Run (turn step) (n+1) [] [false] :=
  .done (Nat.zero_le _) (Nat.succ_le_succ (Nat.zero_le _)) rfl
end Guard

theorem guarded {X : Type} {s f : X → Word} (ok : Word → Bool)
    (h : PolyTime (fun w => [ok w])) (domain : ∀ w, ok w = true ↔ ∃ x, s x = w)
    (a : Space s f) (L : Language) (spec : ∀ w, L w ↔ ∃ x, s x = w ∧ f x = [true])
    (bits : ∀ x, ∃ b : Bool, f x = [b]) : TapeSpace.InPSPACE L := by
  classical
  obtain ⟨i,t,c,k,p,q,r⟩ := a
  refine (language_iff L).mpr ⟨fun w => decide (L w),?_,fun w => by simp⟩
  refine certify (Guard.start_poly h p) (Guard.turn_poly q)
    ((PolynomialBound.power c k).add (PolynomialBound.constant 1)) (fun w => ?_)
  simp only [Guard.start]
  by_cases yes : L w
  · obtain ⟨x,hw,b⟩ := (spec w).mp yes
    rw [ite_eq_left ((domain w).mpr ⟨x,hw⟩),decide_eq_true yes,← b,← hw]
    exact Guard.resume (r x)
  · rw [decide_eq_false yes]
    split
    next good =>
      obtain ⟨x,hw⟩ := (domain w).mp good
      obtain ⟨b,hb⟩ := bits x
      cases b with
      | false =>
        rw [← hb,← hw]
        exact Guard.resume (r x)
      | true => exact (yes ((spec w).mpr ⟨x,hw,hb⟩)).elim
    next => exact Guard.reject _ _

#print axioms guarded
end Bridge.Workspace

namespace FiniteDrawing.Compile
open Complexity SaddleShell Bridge.Workspace
open FreeNet.Physical.Drawing (decodeFile decode_iff)

theorem valid_domain (w : Word) :
    (Indexed.valid w).headD false = true ↔ ∃ x, Binary.code x = w := by
  rw [Indexed.valid_ok,Option.isSome_iff_exists]
  exact exists_congr fun x => decode_iff w x

theorem membership_of_valid_files (r : ContactPolicy) (s : Bool) {f : Binary.File → Bool}
    (a : Space Binary.code (fun x => [f x]))
    (spec : ∀ x, (∃ M : Motion (Binary.data x) r, s = true → M.Strict) ↔ f x = true) :
    Bridge.TapeSpace.InPSPACE (Occurrence.Affine.onWord r s) := by
  apply guarded (fun w => (Indexed.valid w).headD false)
    (Bridge.Emit.head_poly Indexed.valid_poly) valid_domain a _ _ (fun x => ⟨f x,rfl⟩)
  intro w
  simp only [Occurrence.Affine.onWord_iff,spec,List.cons.injEq,and_true]

noncomputable def pointAnswer (r : ContactPolicy) (s : Bool) (x : Binary.File) : Bool := by
  classical
  exact decide (pointQuery x r s).Reachable

theorem pointAnswer_ok (r : ContactPolicy) (s : Bool) (x : Binary.File) :
    pointAnswer r s x = true ↔ Occurrence.Affine.onWord r s (Binary.code x) := by
  simp [pointAnswer,query_ok,Occurrence.Affine.onWord,FreeNet.Physical.Drawing.round_trip]

theorem valid_files_iff (r : ContactPolicy) (s : Bool) :
    Bridge.TapeSpace.InPSPACE (Occurrence.Affine.onWord r s) ↔
      Space Binary.code (fun x => [pointAnswer r s x]) := by
  constructor
  · intro h
    obtain ⟨f,a,spec⟩ := (language_iff _).mp h
    apply (a.pull Binary.code).change
    intro x
    have e := (spec (Binary.code x)).symm.trans (pointAnswer_ok r s x).symm
    simp only [List.cons.injEq,and_true]
    exact Bool.eq_iff_iff.mpr e
  · intro a
    apply guarded (fun w => (Indexed.valid w).headD false)
      (Bridge.Emit.head_poly Indexed.valid_poly) valid_domain a _ _ (fun x => ⟨_,rfl⟩)
    intro w
    simp only [pointAnswer,decide_eq_true_eq,query_ok,Occurrence.Affine.onWord,
      decode_iff,List.cons.injEq,and_true]

#print axioms valid_files_iff
#print axioms membership_of_valid_files
end FiniteDrawing.Compile
