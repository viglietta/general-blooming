import CompileSweepToken
import CompileSubstitute

namespace FiniteDrawing.Compile.Serial
open Complexity ConvexUnfolding Bridge.GateInit
open Bridge.Emit (ones concat concat_spec concat_poly range_spec)
open SectionE.RegisteredPairMaps
open SectionF.RegisteredListFold (encodeList)
open SectionI.Reg (rangeW rangeW_polyTime)
open Sweep
open Computes

variable {X : Type} {s : X → Word} {V : X → Type} {m : X → ℕ}
    (e : ∀ x, V x ≃ Fin (m x)) {n : ℕ}

variable {p : ∀ x, Block (V x) (n+1)}
theorem left_machine (a : Computes s (fun x => stream (affine (e x)) (p x))) :
    Computes s (fun x => stream (affine (e x)) (Test.subst leftTest (p x))) := by
  refine a.substitute (fun _ => leftTest) (fun b => ?_)
  exact ((inner s (fun x => affine (n:=n+1) (e x))).map (leftWord_poly n b)).change
    fun y => leftWord_ok (e y.1) y.2 b

theorem branch_machine (a : Computes s (fun x => stream (affine (e x)) (p x)))
    (i : ∀ x, Line (V x) (n+1)) (v : Computes s (fun x => affine (e x) (i x))) :
    Computes s (fun x => stream (affine (e x)) (branchTest (p x) (i x))) := by
  have g := (v.map (guardWord_poly n)).change fun x => guardWord_ok (e x) (i x)
  have l : Computes s
      (fun x => stream (affine (e x)) (Test.subst (pivotTest (i x)) (p x))) := by
    refine a.substitute (fun x => pivotTest (i x)) (fun b => ?_)
    let c := fun x => affine (n:=n+1) (e x)
    exact ((v.weaken c).combine (inner s c) (fun u z => pivotWord n u z b)
      (pivotWord_poly n b)).change fun y => pivotWord_ok (e y.1) (i y.1) y.2 b
  have r : Computes s
      (fun x => stream (affine (e x)) (Test.subst (rightTest (i x)) (p x))) := by
    refine a.substitute (fun x => rightTest (i x)) (fun b => ?_)
    let c := fun x => affine (n:=n+1) (e x)
    exact ((v.weaken c).combine (inner s c) (fun u z => rightWord n u z b)
      (rightWord_poly n b)).change fun y => rightWord_ok (e y.1) (i y.1) y.2 b
  exact g.conj (l.disj r)

theorem base_machine {q : ∀ x, Block (V x) 0}
    (a : Computes s (fun x => stream (affine (e x)) (q x))) :
    Computes s (fun x => stream (term (e x)) (mapTest Line.base (q x))) := by
  refine a.substitute (fun _ j k => .atom j.base k) (fun b => ?_)
  have h := inner s (fun x => affine (n:=0) (e x))
  exact (h.map (streamAtom_poly b baseWord_poly)).change fun y => by
    rw [baseWord_ok,streamAtom_ok (term (e y.1))]

#print axioms left_machine
#print axioms branch_machine
#print axioms base_machine
end FiniteDrawing.Compile.Serial
