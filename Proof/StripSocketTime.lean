import StripSocket

noncomputable section
namespace PairedInteger.Strip
open FreeNet.Distributed FreeNet.Distributed.Twelve
open FreeNet.Distributed.Twelve.ShellScale.Code FreeNet.Distributed.Twelve.ShellScale.Schedule
open SaddleMount.Strip.Source (explicit_scale)
open SaddleMount.EffectivePlane (lift R)
open scoped Classical
set_option maxHeartbeats 300000
set_option synthInstance.maxSize 512

open SaddleMount.ExplicitNormal (dot)
open SaddleMount.EffectivePlane (Plane)
open SaddleMount.Strip (value)

open SaddleMount.EffectivePlane (cross inner lift_dot)
open SaddleMount.EffectivePlane (det)
open SaddleMount.ExplicitNormal (dot_comm dot_sub dot_scale)
open SaddleMount.Strip (value)
open SaddleMount.Strip.Source (Z wire sourceRadius radial radial_spec)
open SaddleMount.Strip.Source.Station (supportRaw_eq)

open Complexity
open FiniteDrawing.Compile.Serial (Computes)
open SaddleMount.Strip.Source (explicit_scale)

variable {X : Type} {s : X → Word}

structure Cost (s : X → Word) (z : X → Bracket) : Prop where
  a : PlaneQ s (fun i => (z i).a)
  p : VecQ s (fun i => (z i).p)
  q : VecQ s (fun i => (z i).q)
  l : VecQ s (fun i => (z i).l)
  r : VecQ s (fun i => (z i).r)
  x : VecQ s (fun i => (z i).x)
  y : VecQ s (fun i => (z i).y)

theorem next_time {m k : X → ℕ} (h : Tally s m) (j : Tally s k) :
    Tally s (fun i => nextId (m i) (k i)) := by
  have p := j.add (Tally.const s 1)
  exact Count.branch (Count.lt p h) p (Tally.const s 0)

theorem prev_time {m k : X → ℕ} (h : Tally s m) (j : Tally s k) :
    Tally s (fun i => prevId (m i) (k i)) := by
  have u := Tally.const s 1
  exact Count.branch (Count.lt (Tally.const s 0) j) (Count.sub j u) (Count.sub h u)

theorem eq_time {a b : X → Vec} (f : VecQ s a) (g : VecQ s b) :
    Computes s (fun i => [decide (a i = b i)]) := by
  apply ((f.distSq g).eq (Q.const s 0)).change
  intro i
  have v : SaddleMount.ExplicitNormal.distSq (a i) (b i) = 0 ↔ a i = b i := by
    constructor
    · intro h
      by_contra z
      exact (SaddleMount.ExplicitNormal.positive (sub_ne_zero.mpr z)).ne' h
    · intro h
      simp [h,SaddleMount.ExplicitNormal.distSq,dot]
  simp only [v]

theorem vec_branch {a b : X → Vec} {P : X → Prop} [DecidablePred P]
    (h : Computes s (fun x => [decide (P x)])) (f : VecQ s a) (g : VecQ s b) :
    VecQ s (fun i => if P i then a i else b i) := by
  apply (h.choose f g).change
  intro i
  by_cases e : P i <;> simp [e,List.headD]

theorem assemble_time {a : X → Plane} {m idx n : X → ℕ} {f g : X → ℕ → Vec}
    (w : PlaneQ s a) (l : Tally s m) (k : Tally s idx) (r : Tally s n)
    (u : ∀ j, Tally s j → VecQ s (fun i => f i (j i)))
    (v : ∀ j, Tally s j → VecQ s (fun i => g i (j i))) :
    Cost s (fun i => assemble (a i) (f i) (m i) (idx i) (g i) (n i)) := by
  have p := u _ k
  have j := next_time l k
  have x := v _ (Count.sub r (Tally.const s 1))
  have y := v _ (Tally.const s 2)
  have z := eq_time p (v _ (Tally.const s 0))
  exact ⟨w,p,u _ j,u _ (prev_time l k),u _ (next_time l j),vec_branch z x y,vec_branch z y x⟩

variable {n : X → ℕ} {I : ∀ i, SingleCut.Instance (n i)} {b : ∀ i, Blade (I i)}

theorem Start.socket_time (a : Start s I) (u : Computes s (fun i => Serial.code (Sum.inr
    (α:=DividerTree.Support (groups (I i))) (b i)))) :
    Cost s (fun i => socket (I i) (b i)) := by
  let t := fun i => (Sum.inr (b i) : Tile (I i))
  have p := Paired.tile_codes a (fun i => Serial.ordered (I i)) (fun i => explicit_scale (I i))
    a.oldRadius (j:=t) u
  have z := Serial.aboveCode a (fun i => Serial.ordered (I i)) (j:=t) u
  let q := fun i => parent (I i) (t i)
  exact assemble_time a.width.sourceRadius.supportRaw (a.size (t:=q) z) p.one (a.size (t:=t) u)
    (fun _ h => (a.coords (t:=q) z h).1) (fun _ h => (a.coords (t:=t) u h).1)

namespace Cost
variable {z : X → Bracket} (h : Cost s z)
include h
theorem blade : PlaneQ s (fun i => (z i).b) :=
  plane_time h.p (h.q.sub h.p) (h.x.sub h.p) (h.l.sub h.p)
theorem before : PlaneQ s (fun i => (z i).before) :=
  plane_time h.p (h.l.sub h.p) h.a.normal (h.q.sub h.p)
theorem after : PlaneQ s (fun i => (z i).after) :=
  plane_time h.q (h.r.sub h.q) h.a.normal (h.p.sub h.q)
end Cost

#print axioms Start.socket_time
end PairedInteger.Strip
end
