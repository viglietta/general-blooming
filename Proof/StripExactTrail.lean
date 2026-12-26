import StripExactRail

noncomputable section
namespace PairedInteger.Strip
open Complexity FreeNet.Distributed FreeNet.Distributed.Twelve
open FreeNet.Distributed.Twelve.ShellScale.Code
open FreeNet.Distributed.DividerSpine SaddlePolygon SaddlePolygon.Boundary
open SaddleMount.Strip.Source (wire sourceRadius boardWidth explicit_scale)
open SaddleMount.Strip.Source.Station (Chart slope_spec center_spec index_spec mid_spec)
open FiniteDrawing.Compile.Serial (Computes)
open scoped Classical
set_option maxHeartbeats 450000

variable {X : Type} {s : X → Word} {L R : X → Trail} {a b : X → Point} {p : X → ℕ}

structure ReadTrail (s : X → Word) (L : X → Trail) : Prop where
  length : Tally s (fun x => (L x).steps)
  read : ∀ j, Tally s j → XY s (fun x => (L x).pt (j x))

namespace ReadTrail

theorem one (u : XY s a) : ReadTrail s (fun x => Trail.single (a x)) :=
  ⟨Tally.const s 0,fun _ _ => u⟩

theorem pair (u : XY s a) (v : XY s b) : ReadTrail s (fun x => Trail.pair (a x) (b x)) :=
  ⟨Tally.const s 1,fun _ p => XY.branch (Flag.eq p (Tally.const s 0)) u v⟩

theorem join (u : ReadTrail s L) (v : ReadTrail s R) :
    ReadTrail s (fun x => (L x).join (R x)) := by
  have h := u.length.add (Tally.const s 1)
  refine ⟨h.add v.length,fun j p => ?_⟩
  have w : Flag s (fun x => j x ≤ (L x).steps) := (Flag.lt p h).iff fun _ => Nat.lt_succ_iff
  exact XY.branch w (u.read j p) (v.read _ (Count.sub p h))

theorem reverse (u : ReadTrail s L) : ReadTrail s (fun x => (L x).rev) :=
  ⟨u.length,fun _ t => u.read _ (Count.sub u.length t)⟩

theorem branch {F : X → Prop} [DecidablePred F] (t : Flag s F) (u : ReadTrail s L) (v : ReadTrail s R) :
    ReadTrail s (fun x => if F x then L x else R x) := by
  refine ⟨(Count.branch t.run u.length v.length).change (fun x => by dsimp only; split <;> rfl),?_⟩
  intro j h
  have e := XY.branch t (u.read j h) (v.read j h)
  exact ⟨e.x.change (fun x => by split <;> rfl), e.y.change (fun x => by split <;> rfl)⟩

theorem wrap (u : ReadTrail s L) (v : XY s a) (t : Tally s p) :
    XY s (fun x => Trail.Loop.wrap (a x) (L x) (p x)) :=
  XY.branch (Flag.eq t (Tally.const s 0)) v (u.read _ (Count.sub t (Tally.const s 1)))

theorem cycle {K : X → Set Point} {P : ∀ x, Outline (K x)} {i : ∀ x, (P x).Vertex}
    (u : ReadTrail s L) (v : XY s a) (z : ∀ x, Trail.Loop (P x) (a x) (L x))
    (e : ∀ x, i x = (z x).start) (t : Tally s p) :
    XY s (fun x => (View.mk _ (P x) (i x)).atNum (p x)) := by
  have w : i = fun x => (z x).start := funext e
  subst i
  let W := fun x => View.mk _ (P x) (z x).start
  have b : Tally s (fun x => (W x).size) :=
    (u.length.add (Tally.const s 2)).change fun x => congrArg Bridge.Emit.ones (z x).period.symm
  have f : Tally s (fun x => ((W x).select (p x)).val) := by
    apply (Count.branch (Count.lt t b) t (Count.const s 0)).change
    intro x
    dsimp only [View.select]
    split <;> rfl
  have g := u.wrap v f
  have k (x : X) := ((z x).label ((W x).select (p x))).symm
  exact ⟨g.x.change fun x => congrArg Prod.fst (k x),g.y.change fun x => congrArg Prod.snd (k x)⟩

end ReadTrail

structure ReadChain (s : X → Word) (C : X → Chain) : Prop where
  len : Tally s (fun x => (C x).n)
  width : Exact s (fun x => (C x).w)
  rise : Exact s (fun x => (C x).rise)
  finish : Exact s (fun x => (C x).finish)
  entry : ∀ i, Tally s i → Exact s (fun x => (C x).I (i x))
  gradient : ∀ i, Tally s i → Exact s (fun x => slope (C x).I (i x))
  adjust : ∀ i, Tally s i → Exact s (fun x => (C x).adjust (i x))

namespace ReadChain
variable {C : X → Chain} {q : X → ℚ} {w : X → ℝ} {i j : X → ℕ}

theorem data (d : Bool) (c : ∀ x, Chart (q x) d (C x)) (a : Q s q)
    (t : Tally s (fun x => (C x).n)) : ReadChain s C :=
  ⟨t,(Exact.ofQ (a.pow 40)).change (fun x => by rw [Rat.cast_pow,(c x).width]),
    (Exact.ofQ (a.stationRise d t)).change (fun x => (c x).rise_eq),
    (Exact.ofQ (a.stationFinish d t)).change (fun x => (c x).finish_eq),
    fun _ h => (Exact.ofQ (a.stationIndex d h)).change (fun x => by rw [index_spec,(c x).idx]),
    fun _ h => (Exact.ofQ (a.stationSlope d h)).change (fun x => by rw [slope_spec,(c x).idx]),
    fun _ h => (Exact.ofQ (a.stationAdjust d h)).change (fun x => (c x).adjust_eq _)⟩

theorem tip (s : X → Word) (d : Bool) : XY s (fun _ => Chain.bridgeTip d) := by
  have x := (Exact.numeral s 9).div (Exact.numeral s 10)
  have y := (Exact.numeral s 8).div (Exact.numeral s 10)
  cases d
  · exact ⟨x,y⟩
  exact ⟨y,x⟩

variable (h : ReadChain s C)
include h

theorem railPt (d : Bool) (t : Tally s i) (k : Exact s w) :
    XY s (fun x => (C x).anchor d (i x) (w x)) := by
  have y := ((h.entry i t).sub ((h.gradient i t).mul k)).neg.div ((Exact.one s).div h.width)
  cases d
  · exact ⟨k,y⟩
  exact ⟨y,k⟩

theorem cutHeight (t : Tally s i) (k : Exact s w) :
    Exact s (fun x => (C x).cut (i x) (w x)) := by
  have v := t.add (Tally.const s 1)
  have e := (h.entry _ v).add ((Exact.one s).div (Exact.numeral s 2))
  exact e.sub (((h.gradient _ v).add (h.adjust _ t)).mul k)

theorem cutPt (d : Bool) (t : Tally s i) (k : Exact s w) :
    XY s (fun x => (C x).cutAt d (i x) (w x)) := by
  have y := (h.cutHeight t k).neg.div ((Exact.one s).div h.width)
  cases d
  · exact ⟨k,y⟩
  exact ⟨y,k⟩

theorem exitAt (t : Tally s i) : Exact s (fun x => (C x).exit (i x)) := by
  have z := ((Exact.ofQ h.len.stationCenter).change (fun _ => center_spec _)).add
    (h.width.div (Exact.numeral s 2))
  have m := (h.rise.add (h.gradient _ (t.add (Tally.const s 1)))).add (h.adjust _ t)
  exact z.sub ((h.finish.sub (h.cutHeight t z)).div m)

theorem cutEntry (d : Bool) (t : Tally s i) : XY s (fun x => (C x).entry d (i x)) :=
  h.cutPt d t ((Exact.ofQ t.stationMid).change (fun _ => mid_spec _))

theorem cutExit (d : Bool) (t : Tally s i) : XY s (fun x => (C x).outlet d (i x)) :=
  h.cutPt d t (h.exitAt t)

theorem rails (d : Bool) (t : Tally s i) (v : Tally s j) :
    ReadTrail s (fun x => (C x).rails d (i x) (j x)) := by
  refine ⟨Count.add (Count.mul (Count.const s 2) (Count.sub v t)) (Count.const s 1),?_⟩
  intro _ k
  have u := t.add (Count.half k)
  have e := (Exact.ofQ u.stationCenter).change (fun _ => center_spec _)
  have a := h.width.div (Exact.numeral s 2)
  exact XY.branch (Flag.eq (Count.parity k) (Tally.const s 0))
    (h.railPt d u (e.sub a)) (h.railPt d u (e.add a))

theorem runTo (d : Bool) (t : Tally s i) (v : Tally s j) :
    ReadTrail s (fun x => (C x).runTo d (i x) (j x)) := by
  have L := h.rails d t v
  have R := ReadTrail.pair (h.cutEntry d v) (h.cutExit d v)
  exact ReadTrail.branch (Flag.lt v h.len) (L.join R) L

theorem around (d : Bool) (t : Tally s i) (v : Tally s j) :
    ReadTrail s (fun x => (C x).around d (i x) (j x)) := by
  have z := (h.runTo d (t.add (Tally.const s 1)) v).join (ReadTrail.one (h.cutExit d t))
  cases d
  · exact z
  exact z.reverse

#print axioms around
end ReadChain
end PairedInteger.Strip
end
