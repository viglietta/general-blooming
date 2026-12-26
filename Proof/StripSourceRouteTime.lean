import StripSourceRoute
import StripSourceTime
import QuantAssignTime
import GridIndexedArithmetic

namespace PairedInteger
open Complexity ConvexUnfolding SaddleMount ExplicitNormal EffectivePlane Develop Strip Strip.Source
open FiniteDrawing.Binary (pack)
open FiniteDrawing.Compile.Serial (Computes)

variable {X : Type} {s : X → Word} {a b : X → Plane} {l : X → List Hinge} {r : X → ℚ}

theorem PlaneQ.direct (f : PlaneQ s a) (h : Computes s (fun x => traceCode (l x))) :
    PlaneQ s (fun x => Source.direct (l x) (a x)) := by
  have t := (VecQ.const s 0).follow h
  have z := (f.normal.follow h).sub t
  exact PlaneQ.mk z (f.height.add (z.dot t))

theorem PlaneQ.rootHinge (f : PlaneQ s a) (g : PlaneQ s b) (q : Q s r) :
    Computes s (fun x => hingeCode (Source.rootHinge (a x) (b x) (r x))) := by
  have o := (f.normal.smul f.height).add (g.normal.smul g.height)
  exact o.pair (f.normal.pair (f.stripFresh g q).normal)

def pinCode (p : Plane × ℚ) := pairWords (planeCode p.1) (qcode p.2)
def pinTable {m : ℕ} (p : Fin m → Plane) (r : Fin m → ℚ) :=
  pack pinCode (List.ofFn (fun i => (p i,r i)))

variable {m i : X → ℕ} {p : ∀ x, Fin (m x) → Plane} {u : ∀ x, Fin (m x) → ℚ}

theorem pin_time (h : Computes s (fun x => pinTable (p x) (u x)))
    (j : ∀ x, Fin (m x)) (z : Tally s (fun x => (j x).val)) :
    PlaneQ s (fun x => p x (j x)) ∧ Q s (fun x => u x (j x)) := by
  let f := fun x => List.ofFn (fun i => (p x i,u x i))
  have k := packedEntry (s:=s) (xs:=f) (code:=pinCode) h
    (i:=fun x => ⟨(j x).val,by simp [f]⟩) z
  have t : Computes s (fun x => pairWords (planeCode (p x (j x))) (qcode (u x (j x)))) := by
    apply k.change
    intro x
    simp [f,pinCode]
  exact ⟨t.fst,t.snd⟩

theorem hinges_time (f : PlaneQ s a) (h : Computes s (fun x => pinTable (p x) (u x)))
    (k : Tally s i) (d : ∀ x, i x ≤ m x) :
    Computes s (fun x => traceCode (hinges (a x) (p x) (u x) (i x) (d x))) := by
  let idx := Computes.num (n:=i)
  let ctx := Computes.extend s idx
  let j := fun y : Σ x, Fin (i x) => reverseIndex (d y.1) y.2
  have q : Tally ctx (fun y => y.2.val) := Computes.inner s idx
  have l : Tally ctx (fun y => i y.1) := k.weaken idx
  have c : Tally ctx (fun y => (j y).val) := (l.minus (Tally.const ctx 1)).minus q
  obtain ⟨v,w⟩ := pin_time (s:=ctx) (m:=fun y => m y.1)
    (p:=fun y => p y.1) (u:=fun y => u y.1) (h.weaken idx) j c
  have base : PlaneQ ctx (fun y => a y.1) := f.weaken idx
  apply (packedRange (code:=hingeCode) k (fun x t =>
    Source.rootHinge (a x) (p x (reverseIndex (d x) t)) (u x (reverseIndex (d x) t)))
    (base.rootHinge v w)).change
  intro x
  rw [PathList.range_eq]
  rfl

theorem front_time (f : PlaneQ s a) (h : Computes s (fun x => pinTable (p x) (u x))) :
    Computes s (fun x => pack planeCode (frontPlanes (a x) (p x) (u x))) := by
  have len : Tally s m := by
    simpa only [List.length_ofFn] using packedLength (s:=s)
      (xs:=fun x => List.ofFn (fun i => (p x i,u x i))) (code:=pinCode) h
  let idx := Computes.num (n:=m)
  let ctx := Computes.extend s idx
  have q : Tally ctx (fun y => y.2.val) := Computes.inner s idx
  have base : PlaneQ ctx (fun y => a y.1) := f.weaken idx
  have v := hinges_time (s:=ctx) (m:=fun y => m y.1)
    (p:=fun y => p y.1) (u:=fun y => u y.1) base (h.weaken idx)
    (q.add (Tally.const ctx 1)) (fun y => y.2.isLt)
  apply (packedRange (code:=planeCode) len (fun x j =>
    Source.direct (hinges (a x) (p x) (u x) (j.val+1) j.isLt) (a x)) (base.direct v)).change
  intro x
  rw [PathList.range_eq]
  rfl

theorem support_program :
    ∃ w : Word → Word, PolyTime w ∧
      ∀ {m : ℕ} (a : Plane) (p : Fin m → Plane) (u : Fin m → ℚ),
        dot a.1 a.1 = 1 → (∀ j, dot (p j).1 (p j).1 = 1) → (∀ j, dot (p j).1 a.1 = 0) →
        (∀ j, 1 ≤ (u j)^2) →
        w (pairWords (planeCode a) (pinTable p u)) = pack planeCode (supports a p u m) := by
  let Y := Σ m : ℕ, Plane × (Fin m → Plane) × (Fin m → ℚ)
  let src := fun z : Y => pairWords (planeCode z.2.1) (pinTable z.2.2.1 z.2.2.2)
  have f : PlaneQ src (fun z => z.2.1) := (Computes.source src).fst
  obtain ⟨w,t,e⟩ := front_time (m:=Sigma.fst) (p:=fun z => z.2.2.1)
    (u:=fun z => z.2.2.2) f (Computes.source src).snd
  refine ⟨w,t,fun {m} a p u ha hn hp hr => ?_⟩
  rw [←front_eq ha hn hp hr]
  exact e ⟨m,a,p,u⟩

#print axioms support_program
end PairedInteger
