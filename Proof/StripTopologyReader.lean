import StripTopologyLabels

noncomputable section
namespace PairedInteger.Strip.Topology
open FreeNet.Distributed FreeNet.Distributed.Twelve
open FreeNet.Distributed.Twelve.ShellScale.Code FreeNet.Distributed.Twelve.ShellScale.Schedule
open SaddleMount.Strip.Source (explicit_scale)
open SaddleShell.DividerMotion
open scoped Classical
set_option maxHeartbeats 430000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 100000
variable {m : ℕ} {J : SingleCut.Instance m}
open Complexity
open FiniteDrawing.Compile.Serial (Computes)
open FiniteDrawing.Binary (pack)
open ConvexUnfolding.SectionF.RegisteredListFold (encodeList)
open SaddleMount.EffectivePlane (Plane)
variable {X : Type} {s : X → Word} {n : X → ℕ} {I : ∀ x, SingleCut.Instance (n x)}
    {i j : ∀ x, Tile (I x)} {v : ∀ x, Fin (sideCount (I x) (i x))}
    {k : X → ℕ} {P : ∀ x, Pattern (I x)} {H : ∀ x, (P x).Coating (k x)}
namespace Read

theorem located {U : Type} (name : U → Word) (u : U) {l : List U}
    (h : l.Nodup) (m : u ∈ l) :
    l.flatMap (fun x => if u = x then name x else []) = name u := by
  induction l with
  | nil => contradiction
  | cons a l ih =>
    obtain ⟨p,q⟩ := List.nodup_cons.mp h
    rcases List.mem_cons.mp m with rfl|e
    · have d : l.flatMap (fun x => if u = x then name x else []) = [] := by
        rw [List.flatMap_eq_nil_iff]
        intro x k
        rw [ite_eq_right (by rintro rfl; exact p k)]
      rw [List.flatMap_cons,d,ite_eq_left rfl,List.append_nil]
    rw [List.flatMap_cons,ite_eq_right (by rintro rfl; exact p e),List.nil_append,ih q e]

theorem select {U : X → Type} [∀ x, Serial.Layout (U x)] [∀ x, FreeNet.SerialTag (U x)]
    (ls : Serial.Listed s U) (u : ∀ x, U x)
    (p : Flag (Computes.extend s (Serial.labels U)) (fun y => u y.1 = y.2)) :
    Computes s (fun x => Serial.code (u x)) := by
  have t := p.run.choose (Computes.inner s (Serial.labels U)) (Computes.const _ [])
  refine (Computes.many (A:=U) (c:=Serial.labels U) (l:=fun x => Serial.list (U x))
    (fun x i => if u x = i then Serial.code i else []) ls.words
    (t.change (fun y => by simp [List.headD]))).change ?_
  intro x
  exact located _ _ (Serial.nodup _) (Serial.total _)

theorem incident (a : Start s I) (t : Computes s (fun x => Serial.code (i x))) (p : Tally s k)
    (h : ∀ x, Hinge (I x) (i x) (k x) (j x)) :
    Computes s (fun x => Serial.code (j x)) := by
  let L := Serial.labels (fun x => Tile (I x))
  apply select (Serial.tiles a) j
  apply (target (s:=Computes.extend s L) (I:=fun y => I y.1) (i:=fun y => i y.1)
    (k:=fun y => k y.1) (j:=fun y => y.2) (a.weaken L) (t.weaken L) (p.weaken L)
    (Computes.inner s L)).iff
  intro y
  exact ⟨fun e => unique (h y.1) e,fun d => d ▸ h y.1⟩

end Read

structure Reader (s : X → Word) (H : ∀ x, (P x).Coating (k x)) : Prop where
  source : Start s I
  places : Tally s k
  body : PlaneQ (Computes.extend s (Serial.labels (fun x => Tile (I x))))
    (fun y => (H y.1).base y.2)
  cuts : PlaneQ (Computes.extend s (Serial.labels (fun x => FreeSlot (I x))))
    (fun y => (H y.1).plane y.2.1 y.2.2.val)

namespace Reader
attribute [local irreducible] sideCount
variable (w : Reader s H)
include w

theorem base (t : Computes s (fun x => Serial.code (i x))) :
    PlaneQ s (fun x => (H x).base (i x)) :=
  w.body.lift (fun x => ⟨x,i x⟩) ((Computes.source s).pair t)

theorem cut (t : Computes s (fun x => Serial.code (i x))) (q : Tally s (fun x => (v x).val))
    (h : ∀ x, Free (I x) (i x) (v x).val) :
    PlaneQ s (fun x => (H x).plane (i x) (v x)) :=
  w.cuts.lift (fun x => ⟨x,i x,⟨v x,h x⟩⟩) ((Computes.source s).pair (t.pair q))

theorem depth : Q s (fun x => rimDepth (k x)) :=
  w.places.stripParameter.stripSpan.pow 2

theorem shifted (t : Computes s (fun x => Serial.code (i x))) {z : X → ℚ} (e : Q s z) :
    PlaneQ s (fun x => (H x).shifted (i x) (z x)) :=
  (w.base (i:=i) t).offset (e.mul w.depth).neg

theorem lift {Y : Type} {u : Y → Word} (f : Y → X) (h : Computes u (fun y => s (f y))) :
    Reader u (fun y => H (f y)) := by
  refine ⟨w.source.lift f h,w.places.lift f h,?_,?_⟩
  · let L := Serial.labels (fun y => Tile (I (f y)))
    have v := (h.weaken L).pair (Computes.inner u L)
    exact w.body.lift (fun y : Σ y, Tile (I (f y)) => ⟨f y.1,y.2⟩) v
  let L := Serial.labels (fun y => FreeSlot (I (f y)))
  have v := (h.weaken L).pair (Computes.inner u L)
  exact w.cuts.lift (fun y : Σ y, FreeSlot (I (f y)) => ⟨f y.1,y.2⟩) v

theorem restrict (A : X → Prop) : Reader (fun x : Subtype A => s x.val) (fun x => H x.val) :=
  w.lift Subtype.val (Computes.source _)

theorem via (t : Computes s (fun x => Serial.code (i x))) (q : Tally s (fun x => (v x).val))
    (h : ∀ x, ¬Free (I x) (i x) (v x).val) {z : X → ℚ} (e : Q s z) :
    PlaneQ s (fun x => (H x).adjacent (i x) (v x) (z x)) := by
  have m (x) : ∃ j, Hinge (I x) (i x) (v x).val j := not_forall_not.mp (h x)
  choose j g using m
  have r := Read.incident (i:=i) (j:=j) w.source t q g
  have a : Flag s (fun x => j x = i x) := (Serial.tiles w.source).same (i:=j) (j:=i) r t
  have b := Read.above (i:=j) w.source r
  have y : Computes s (fun x => Serial.code (if j x = i x then parent (I x) (j x) else j x)) := by
    apply (a.choose b r).change
    intro x
    by_cases h : j x = i x <;> simp [h,List.headD]
  refine (w.shifted (i:=fun x => if j x = i x then parent (I x) (j x) else j x) y e).change ?_
  intro x
  dsimp only [Pattern.Coating.adjacent]
  rw [linked_iff.mpr (g x)]

omit w in
theorem bifurcate {A : X → Prop} {g : X → Plane} (u : Flag s A)
    (p : PlaneQ (fun x : Subtype A => s x.val) (fun x => g x.val))
    (q : PlaneQ (fun x : {x // ¬ A x} => s x.val) (fun x => g x.val)) : PlaneQ s g :=
  splitWord (P:=A) (u:=fun x => planeCode (g x)) u.run p q

theorem outside (t : Computes s (fun x => Serial.code (i x))) (q : Tally s (fun x => (v x).val))
    (h : ∀ x, Free (I x) (i x) (v x).val) (z : X → ℚ) :
    PlaneQ s (fun x => (H x).adjacent (i x) (v x) (z x)) := by
  refine (w.cut (i:=i) (v:=v) t q h).change ?_
  intro x
  dsimp only [Pattern.Coating.adjacent]
  rw [free_iff.mpr (h x)]

theorem adjacent (t : Computes s (fun x => Serial.code (i x))) (q : Tally s (fun x => (v x).val))
    {z : X → ℚ} (e : Q s z) :
    PlaneQ s (fun x => (H x).adjacent (i x) (v x) (z x)) := by
  let F := fun x => Free (I x) (i x) (v x).val
  have u := Read.free (i:=i) w.source t q
  refine bifurcate (A:=F) (g:=fun x => (H x).adjacent (i x) (v x) (z x)) u ?_ ?_
  · let a := Computes.source (fun x : Subtype F => s x.val)
    exact (w.restrict F).outside (i:=fun x : Subtype F => i x.val) (v:=fun x : Subtype F => v x.val)
      (t.lift Subtype.val a) (q.lift Subtype.val a) (fun x => x.property) (fun x => z x.val)
  let a := Computes.source (fun x : {x // ¬ F x} => s x.val)
  exact (w.restrict (fun x => ¬ F x)).via (i:=fun x : {x // ¬ F x} => i x.val) (v:=fun x : {x // ¬ F x} => v x.val)
    (t.lift Subtype.val a) (q.lift Subtype.val a) (fun x => x.property)
    (z:=fun x => z x.val) (e.lift Subtype.val a)

theorem point (t : Computes s (fun x => Serial.code (i x))) (q : Tally s (fun x => (v x).val))
    {z : X → ℚ} (e : Q s z) :
    VecQ s (fun x => (H x).pointAt (i x) (v x) (z x)) :=
  (w.shifted (i:=i) t e).meet (w.adjacent (i:=i) (v:=v) t q e)
    (w.adjacent (i:=i) (v:=fun x => back (v x)) t
      (Read.previous (e:=v) (w.source.size (t:=i) t) q) e)

#print axioms point

#print axioms shifted
#print axioms Read.incident
end Reader
end PairedInteger.Strip.Topology
end
