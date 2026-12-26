import GridIndexedStampTime

noncomputable section
namespace TriangleTree.Book.Jacket.Repaired.Short.Writer
open Growth Growth.Cover Output Casing
open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open Comparisons Comparisons.Wing FanSample
open SaddleMount SaddleMount.ExplicitNormal SaddleMount.EffectivePlane
open SaddleMount.TrianglePair SaddleMount.TrianglePair.Approx
open SaddleMount.TrianglePair.Wing.Zig (Panel)
open FiniteDrawing.Binary (pack)
open FiniteDrawing.Compile.Serial (Computes)
open Bridge.Emit (ones)
open Complexity ConvexUnfolding PairedInteger PairedInteger.PathList
open scoped Classical
set_option maxHeartbeats 180000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 100000

variable {X : Type} {s : X → Word} {v : X → Source}
variable {t : ∀ x, Piece (v x).I} {i j : ∀ x, Identifier (v x).I} {D : ∀ x, Stamp (v x).I}

structure HeaderQ (s : X → Word) (v : X → Source) (t : ∀ x, Piece (v x).I) : Prop where
  side : FlagQ s (fun x => firstCover (v x).I (t x))
  fst : IDQ s v (fun x => firstID (v x).I (t x))
  snd : IDQ s v (fun x => secondID (v x).I (t x))
  tip : IDQ s v (fun x => pick (v x).I (t x))

theorem header_time (h : Computes s (fun x => (v x).header (t x))) : HeaderQ s v t :=
  ⟨h.fst,h.snd.fst,h.snd.snd.fst,h.snd.snd.snd⟩

theorem StampQ.atSide (h : StampQ s v D) {d : X → Bool} (hd : FlagQ s d)
    (p : IDQ s v i) : VecQ s (fun x => (D x).P (d x,i x)) :=
  hd.select (g:=fun x b => (D x).P (b,i x)) (h.point p)

theorem FrameQ.atSide (h : FrameQ s v) {d : X → Bool} (hd : FlagQ s d)
    (p : IDQ s v i) : VecQ s (fun x => (v x).grid (d x,i x)) :=
  hd.select (g:=fun x b => (v x).grid (b,i x)) (p.atTable (u:=fun x => (v x).grid) h.data)

theorem HeaderQ.carrier (h : HeaderQ s v t) (w : StampQ s v D) :
    BoundaryQ s (fun x => Short.carrier (v x).I (t x) (D x)) :=
  BoundaryQ.mk (w.atSide h.side h.fst) (w.atSide h.side h.snd)
    (w.atSide h.side.flip h.fst) (w.atSide h.side.flip h.snd)
    (h.side.select (g:=fun x => (D x).plane) w.plane) (w.pin h.fst) (w.pin h.snd)
    (h.side.flip.select (g:=fun x => (D x).plane) w.plane)

theorem HeaderQ.request (h : HeaderQ s v t) (f : FrameQ s v) :
    RequestQ s (fun x => Short.request (v x).I (v x).grid (v x).bits (t x)) :=
  RequestQ.proposal (f.atSide h.side h.fst) (f.atSide h.side h.snd)
    (f.atSide h.side.flip h.fst) (f.atSide h.side.flip h.snd)
    (f.atSide h.side h.tip) (f.atSide h.side.flip h.tip) f.bits

theorem HeaderQ.extend (h : HeaderQ s v t) (f : FrameQ s v) (w : StampQ s v D) :
    StampQ s v (fun x => Short.extend (v x).I (v x).grid (v x).bits (t x) (D x)) := by
  have a := (h.carrier w).front (h.request f)
  have c := (h.carrier w).back (h.request f)
  constructor
  · intro i p b
    exact byTest (p.eq h.tip) (byTest (h.side.target b) a.point c.point) (w.point p b)
  · intro i p
    exact byTest (p.eq h.tip) c.left.normal (w.pin p)
  intro b
  exact byTest (h.side.target b) a.base.normal c.base.normal

theorem StampQ.byTest {D' : ∀ x, Stamp (v x).I} {p : X → Prop} [DecidablePred p]
    (z : FlagQ s (fun x => decide (p x))) (a : StampQ s v D) (b : StampQ s v D') :
    StampQ s v (fun x => if p x then D x else D' x) := by
  constructor
  · intro i u c
    apply (Writer.byTest z (a.point u c) (b.point u c)).change
    intro x
    dsimp only
    split <;> rfl
  · intro i u
    apply (Writer.byTest z (a.pin u) (b.pin u)).change
    intro x
    dsimp only
    split <;> rfl
  intro c
  apply (Writer.byTest z (a.plane c) (b.plane c)).change
  intro x
  dsimp only
  split <;> rfl

theorem FrameQ.calculate (f : FrameQ s v) {k : ℕ}
    (z : Computes s (fun x => (v x).record k (t x))) :
    StampQ s v (fun x => Short.calculate (v x).I (v x).grid (v x).bits (v x).west (v x).east k (t x)) := by
  induction k generalizing t with
  | zero => exact f.seed (t:=t) z
  | succ k ih =>
    have a := f.seed (t:=t) z.fst
    have c := ih (t:=fun x => prev (v x).I (t x)) z.snd.snd.snd
    have h := header_time (v:=v) (t:=t) z.snd.snd.fst
    exact StampQ.byTest (p:=fun x => depth (v x).I (t x) = 0) z.snd.fst a (h.extend f c)

theorem FrameQ.result (f : FrameQ s v)
    (z : Computes s (fun x => (v x).record 17 (t x))) :
    StampQ s v (fun x => Short.result (v x).I (v x).grid (v x).bits (v x).west (v x).east (t x)) := by
  have e : (fun x => Short.calculate (v x).I (v x).grid (v x).bits (v x).west (v x).east 17 (t x)) =
      (fun x => Short.result (v x).I (v x).grid (v x).bits (v x).west (v x).east (t x)) :=
    funext fun x => sufficient (v x).I _ _ _ _ (depth_bound (v x).I (t x))
  rw [← e]
  exact f.calculate (t:=t) (k:=17) z

#print axioms FrameQ.result
end TriangleTree.Book.Jacket.Repaired.Short.Writer
end
