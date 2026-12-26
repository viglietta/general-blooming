import StripSocketLast

noncomputable section
namespace PairedInteger.Strip.Socket
open FreeNet.Distributed FreeNet.Distributed.Twelve
open FreeNet.Distributed.Twelve.ShellScale.Code FreeNet.Distributed.Twelve.ShellScale.Schedule
open SaddleMount.EffectivePlane (Plane)
open SaddleMount.Strip (value value_smul)
open Complexity ConvexUnfolding
open FiniteDrawing.Compile.Serial (Computes)
open FiniteDrawing.Binary (pack)
open scoped Classical
set_option maxHeartbeats 230000
set_option synthInstance.maxSize 512

open SaddleMount.Strip.Source (crease explicit_scale)
open SaddleMount.Strip.Source (correction_small)
open SaddleMount.Strip (parameter)
open SaddleMount.EffectivePlane (Plane)
open SaddleMount.ExplicitNormal (dot)
open SaddleMount.Strip.Source (tangentPlane makeSide)

variable {m : ℕ} (J : SingleCut.Instance m)

def entryTest (a : Plane) (d : Bool) (k : Fin (groups J)) : Bool :=
  let i : Tile J := .inl (some (d,k))
  let w := (sides J i).2
  decide (value (label J i w) a * value (label J i (nextId (sideCount J i) w)) a = 0)

def headAt (t : DividerTree.Support (groups J)) (a : Plane) :=
  lastMiss (entryTest J a (turn t)) (depth t) (depth_bound t)

theorem head_le (t : DividerTree.Support (groups J)) (a : Plane) :
    headAt J t a ≤ depth t := start_bound _ _ _

theorem head_at_root (a : Plane) : headAt J none a = 0 := Nat.eq_zero_of_le_zero (head_le J none a)

theorem head_same {a : Plane} {r : ℚ} (hr : r ≠ 0) (t : DividerTree.Support (groups J)) :
    headAt J t (r • a) = headAt J t a := by
  have e : entryTest J (r • a) (turn t) = entryTest J a (turn t) := by
    funext k
    simp [entryTest,value_smul,hr]
  rw [headAt,e];rfl

theorem head_before (a : Plane) (d : Bool) (i : Fin (groups J)) :
    headAt J (some (d,i)) a =
      if entryTest J a d i then headAt J (DividerSpine.before d i) a else i.val+1 := by
  change lastMiss (entryTest J a d) (i.val+1) i.isLt = _
  rw [last_step]
  change (if entryTest J a d i then lastMiss (entryTest J a d) i.val i.isLt.le else _) = _
  refine congrArg (fun z => if entryTest J a d i then z else i.val+1) ?_
  rcases i with ⟨_|i,hi⟩
  · rw [show DividerSpine.before d ⟨0,hi⟩ = none by simp [DividerSpine.before],head_at_root]
    rfl
  simp [DividerSpine.before,headAt,depth,turn]

variable {X : Type} {s : X → Word} {n : X → ℕ} {I : ∀ x, SingleCut.Instance (n x)}
  {t : ∀ x, DividerTree.Support (groups (I x))} {g : X → Plane}
  {i : ∀ x, Fin (groups (I x))} {q : X → Bool}

theorem entry_time (a : Start s I) (r : PlaneQ s g)
    (d : Computes s (fun x => [q x])) (h : Tally s (fun x => (i x).val)) :
    Computes s (fun x => [entryTest (I x) (g x) (q x) (i x)]) := by
  let p := fun x => (Sum.inl (some (q x,i x)) : Tile (I x))
  have u : Computes s (fun x => Serial.code (p x)) := (Computes.const s [false,false]).cat (d.pair h)
  have y := Paired.tile_codes a (fun x => Serial.ordered (I x)) (fun x => explicit_scale (I x))
    a.oldRadius (j:=p) u
  have v := (a.coords (t:=p) u y.two).1
  have w := (a.coords (t:=p) u (next_time (a.size (t:=p) u) y.two)).1
  exact (((v.dot r.normal).sub r.height).mul ((w.dot r.normal).sub r.height)).eq (Q.const s 0)

theorem head_time (a : Start s I) (r : PlaneQ s g)
    (h : Tally s (fun x => DividerTree.phase (t x))) :
    Tally s (fun x => headAt (I x) (t x) (g x)) := by
  have q := phase_info (c:=t) h
  let d := fun x => depth (t x)
  let f := Computes.num (n:=d)
  let ctx := Computes.extend s f
  refine last_cost (p:=fun x => entryTest (I x) (g x) (turn (t x))) (h:=fun x => depth_bound (t x))
    q.1 ?_
  exact entry_time (s:=ctx) (n:=fun y => n y.1) (I:=fun y => I y.1)
    (q:=fun y => turn (t y.1)) (i:=fun y => y.2.castLE (depth_bound (t y.1)))
    (a.lift Sigma.fst (Computes.outer s f)) (r.weaken f) (q.2.weaken f) (Computes.inner s f)

#print axioms head_time
end PairedInteger.Strip.Socket
end
