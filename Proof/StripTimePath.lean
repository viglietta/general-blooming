import StripTime
import StripPath

namespace SaddleMount.Strip
open ExplicitNormal EffectivePlane

theorem path_total {k j : ℕ} (bs : List Plane) {a c : Plane} (g : Carry j c)
    (hp : planeBound k a) (hs : ∀ b ∈ bs, planeBound k b) :
    Carry (j + bs.length * (16*k+21)) (path bs a c) := by
  induction bs generalizing a c j with
  | nil => simpa [path] using g
  | cons b bs ih =>
    have t := hs b (List.mem_cons_self ..)
    have u : Carry (j + (16*k+21)) (child a b c) := by
      rw [show j+(16*k+21) = j + (2*(4*(1+(k+k+1)))+5) by omega]
      exact (g.total (carry (midpoint_height hp t))).flip
    rw [path,List.length_cons,Nat.succ_mul,← add_assoc,add_right_comm]
    exact ih u t (fun p h => hs p (List.mem_cons_of_mem b h))

end SaddleMount.Strip

namespace PairedInteger
open Complexity ConvexUnfolding SaddleMount ExplicitNormal EffectivePlane Strip
open FiniteDrawing.Binary (pack)
open FiniteDrawing.Compile.Serial (Computes)

def stripState (y : Plane × Plane) := pairWords (planeCode y.1) (planeCode y.2)
def stripPathStep (y : Plane × Plane) (b : Plane) := (b,child y.1 b y.2)

theorem stripPathFold (a c : Plane) (bs : List Plane) :
    bs.foldl stripPathStep (a,c) = (Strip.last bs a, Strip.path bs a c) := by
  induction bs generalizing a c with
  | nil => rfl
  | cons b bs ih =>
    rw [List.foldl_cons,stripPathStep,ih]
    rfl

theorem last_length {k : ℕ} {a : Plane} {bs : List Plane} (pa : (planeCode a).length ≤ k)
    (ps : ∀ b ∈ bs, (planeCode b).length ≤ k) :
    (planeCode (Strip.last bs a)).length ≤ k := by
  induction bs generalizing a with
  | nil => exact pa
  | cons b bs ih =>
    rw [Strip.last]
    exact ih (ps b (List.mem_cons_self ..)) (fun p h => ps p (List.mem_cons_of_mem b h))

variable {X : Type} {s : X → Word} {a b c : X → Plane} {l : X → List Plane}

theorem PlaneQ.neg (f : PlaneQ s a) : PlaneQ s (fun x => -a x) :=
  PlaneQ.mk f.normal.neg f.height.neg

theorem PlaneQ.child (f : PlaneQ s a) (g : PlaneQ s b) (h : PlaneQ s c) :
    PlaneQ s (fun x => Strip.child (a x) (b x) (c x)) :=
  ((f.through g (Q.const s (1/2))).move h).neg

theorem strip_path_step_time :
    Computes (fun y : (Plane × Plane) × Plane => pairWords (stripState y.1) (planeCode y.2))
      (fun y => stripState (stripPathStep y.1 y.2)) := by
  let u := fun y : (Plane × Plane) × Plane => pairWords (stripState y.1) (planeCode y.2)
  have f : PlaneQ u (fun y => y.1.1) := (Computes.source u).fst.fst
  have g : PlaneQ u (fun y => y.2) := (Computes.source u).snd
  have h : PlaneQ u (fun y => y.1.2) := (Computes.source u).fst.snd
  exact g.pair (f.child g h)

theorem strip_path_time (start : PlaneQ s a) (base : PlaneQ s c)
    (items : Computes s (fun x => pack planeCode (l x))) :
    Computes s (fun x => stripState ((l x).foldl stripPathStep (a x,c x))) := by
  have d := Tally.length base
  have lsize := Tally.length items
  have k := (Tally.length start).add lsize
  have n := ((Tally.const s 33).mul (((Tally.const s 4).mul d).add
    (lsize.mul (((Tally.const s 16).mul k).add (Tally.const s 21))))).add (Tally.const s 82)
  have cost := (((Tally.const s 2).mul k).add (Tally.const s 1)).add n
  refine fold_time (u:=stripPathStep) (f:=stripState) (g:=planeCode) (a:=fun x => (a x,c x))
    (l:=l) strip_path_step_time (start.pair base) items cost ?_
  intro x j t eq
  obtain ⟨len,all⟩ := tail_limit planeCode j t (k:=(pack planeCode (l x)).length) (by rw [← eq])
  let cap := (planeCode (a x)).length + (pack planeCode (l x)).length
  have pa : (planeCode (a x)).length ≤ cap := Nat.le_add_right _ _
  have ps : ∀ b ∈ j, (planeCode b).length ≤ cap :=
    fun b h => (all b h).trans (Nat.le_add_left _ _)
  have e := last_length pa ps
  have z := path_total j (Strip.carry (plane_height (x:=c x) le_rfl))
    (plane_height pa) (fun b h => plane_height (ps b h))
  have r := plane_length (z.height.mono (Nat.add_le_add_left (Nat.mul_le_mul_right _ len) _))
  rw [stripPathFold,stripState,pairWords_length]
  dsimp only
  unfold cap at e r
  omega

theorem PlaneQ.path (start : PlaneQ s a) (base : PlaneQ s c)
    (items : Computes s (fun x => pack planeCode (l x))) :
    PlaneQ s (fun x => Strip.path (l x) (a x) (c x)) := by
  have f := strip_path_time start base items
  simp only [stripPathFold,stripState] at f
  exact f.snd

theorem strip_path_program :
    ∃ u : Word → Word, PolyTime u ∧ ∀ (a c : Plane) (bs : List Plane),
      u (pairWords (stripState (a,c)) (pack planeCode bs)) =
        planeCode (Strip.path bs a c) := by
  let input := fun y : (Plane × Plane) × List Plane =>
    pairWords (stripState y.1) (pack planeCode y.2)
  have start : PlaneQ input (fun y => y.1.1) := (Computes.source input).fst.fst
  have base : PlaneQ input (fun y => y.1.2) := (Computes.source input).fst.snd
  have items : Computes input (fun y => pack planeCode y.2) := (Computes.source input).snd
  obtain ⟨u,t,h⟩ := start.path base (l:=Prod.snd) items
  exact ⟨u,t,fun a c bs => h ((a,c),bs)⟩

#print axioms PlaneQ.path
#print axioms strip_path_program

end PairedInteger
