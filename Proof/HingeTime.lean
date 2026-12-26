import LengthBridge

namespace PairedInteger
open Complexity ConvexUnfolding ExplicitFile
open FreeNet.BitGrid SaddleMount ExplicitNormal EffectivePlane Develop
open FiniteDrawing.Binary (pack)
open FiniteDrawing.Compile.Serial (Computes)

def hingeCode (h : Hinge) := pairWords (vcode h.o) (pairWords (vcode h.a) (vcode h.b))
def traceCode := pack hingeCode
def turnStep (p : V) (h : Hinge) := h.act p

theorem hinge_small {k : ℕ} {h : Hinge} (b : (hingeCode h).length ≤ k) : h.small k := by
  simp only [hingeCode,pairWords_length] at b
  exact ⟨v_height (by omega),v_height (by omega),v_height (by omega)⟩

set_option maxHeartbeats 480000 in
theorem turn_time :
    Computes (fun y : V × Hinge => pairWords (vcode y.1) (hingeCode y.2))
      (fun y => vcode (turnStep y.1 y.2)) := by
  let s := fun y : V × Hinge => pairWords (vcode y.1) (hingeCode y.2)
  have h : Computes s (fun y => pairWords (vcode y.1)
    (pairWords (vcode y.2.o) (pairWords (vcode y.2.a) (vcode y.2.b)))) := Computes.source s
  have c : VecQ s (fun y => y.2.o) := Computes.fst (Computes.snd h)
  have a : VecQ s (fun y => y.2.a) := Computes.fst (Computes.snd (Computes.snd h))
  have b : VecQ s (fun y => y.2.b) := Computes.snd (Computes.snd (Computes.snd h))
  have u : VecQ s (fun y => y.1) := Computes.fst h
  change VecQ s (fun y => turn y.2.o y.2.a y.2.b y.1)
  exact VecQ.turn c a b u

theorem trace_eq (p : V) (l : List Hinge) : l.foldl turnStep p = applyPath l p := by
  induction l generalizing p with
  | nil => rfl
  | cons h l ih => rw [List.foldl_cons,ih]; rfl

variable {X : Type} {s : X → Word} {p o : X → V} {l : X → List Hinge}

theorem VecQ.follow (a : VecQ s p) (hs : Computes s (fun x => traceCode (l x))) :
    VecQ s (fun x => applyPath (l x) (p x)) := by
  simp only [← trace_eq]
  have d := Tally.length a
  have k := Tally.length hs
  have cost := ((Tally.const s 15).mul (((Tally.const s 3).mul d).add
    (k.mul (((Tally.const s 78).mul k).add (Tally.const s 50))))).add (Tally.const s 37)
  refine fold_time (u:=turnStep) (f:=vcode) (g:=hingeCode) (a:=p) (l:=l)
    turn_time a hs cost ?_
  intro x j t eq
  obtain ⟨len,all⟩ := tail_limit hingeCode j t (k:=(traceCode (l x)).length)
    (by rw [← eq]; exact le_rfl)
  have b := path_limit (l:=j) (fun h m => hinge_small (all h m))
    (start (v_height (x:=p x) le_rfl))
  rw [trace_eq]
  exact v_length (b.bound.mono (Nat.add_le_add_left (Nat.mul_le_mul_right _ len) _))

theorem VecQ.place (a : VecQ s p) (hs : Computes s (fun x => traceCode (l x))) (z : VecQ s o) :
    VecQ s (fun x => Develop.place (o x) (l x) (p x)) :=
  VecQ.sub (VecQ.follow a hs) z

#print axioms VecQ.place
end PairedInteger
