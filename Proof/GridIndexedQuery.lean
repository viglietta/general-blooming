import GridIndexedCalculate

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
set_option maxHeartbeats 200000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 100000

namespace Source
variable (v : Source)
structure Query (v : Source) where
  t : Piece v.I
  strip : Bool
  side : Bool
  first : Bool

def query : Skin v.I → Query v
  | .inl (.inl (.inl i)) => ⟨piece v.I i,false,false,false⟩
  | .inl (.inl (.inr j)) => ⟨owner v.I none,true,flag v.I none j,leftFlag v.I none⟩
  | .inl (.inr i) => ⟨piece v.I i,false,true,false⟩
  | .inr ⟨p,j⟩ => ⟨owner v.I (some p),true,flag v.I (some p) j,leftFlag v.I (some p)⟩

def read (a : Query v) :=
  let R := result v.I v.grid v.bits v.west v.east
  if a.strip then sideNormal v.I v.grid v.bits a.t (R (prev v.I a.t)) a.first a.side
  else (R a.t).plane a.side

theorem read_ok (w : Skin v.I) : v.read (v.query w) = v.direction w := by
  rcases w with ((i|j)|i)|⟨p,j⟩ <;> rfl

def queryCode (a : Query v) := pairWords (v.header a.t) (pairWords (v.record 17 a.t)
  (pairWords (v.record 17 (prev v.I a.t)) (pairWords [a.strip] (pairWords [a.side] [a.first]))))

def directionCode (w : Skin v.I) := v.queryCode (v.query w)
end Source

variable {X : Type} {s : X → Word} {v : X → Source}
variable {t : ∀ x, Piece (v x).I} {i j : ∀ x, Identifier (v x).I} {D : ∀ x, Stamp (v x).I}

theorem HeaderQ.side_normal (h : HeaderQ s v t) (f : FrameQ s v) (w : StampQ s v D)
    {a b : X → Bool} (u : FlagQ s a) (z : FlagQ s b) :
    VecQ s (fun x => sideNormal (v x).I (v x).grid (v x).bits (t x) (D x) (a x) (b x)) := by
  have r := (h.carrier w).front (h.request f)
  have l := (h.carrier w).back (h.request f)
  have r' := u.branch r.left.normal r.right.normal
  have l' := u.branch l.left.normal l.right.normal
  apply (z.branch r' l').change
  intro x
  simp only [sideNormal]
  cases b x <;> rfl

theorem read_core (f : FrameQ s v)
    (q : HeaderQ s v t)
    {D D' : ∀ x, Stamp (v x).I} (g : StampQ s v D) (b : StampQ s v D')
    {strip side first : X → Bool} (i : FlagQ s strip) (j : FlagQ s side) (k : FlagQ s first) :
    VecQ s (fun x => if strip x then sideNormal (v x).I (v x).grid (v x).bits (t x) (D' x)
      (first x) (side x) else (D x).plane (side x)) :=
  i.branch (q.side_normal f b k j) (j.select (g:=fun x => (D x).plane) g.plane)

theorem FrameQ.read (f : FrameQ s v) {a : ∀ x, (v x).Query}
    (u : Computes s (fun x => (v x).queryCode (a x))) :
    VecQ s (fun x => (v x).read (a x)) := by
  unfold Source.queryCode at u
  have q := header_time (v:=v) (t:=fun x => (a x).t) u.fst
  have g := f.result (t:=fun x => (a x).t) u.snd.fst
  have b := f.result (t:=fun x => prev (v x).I (a x).t) u.snd.snd.fst
  exact read_core f q g b (strip:=fun x => (a x).strip) (side:=fun x => (a x).side)
    (first:=fun x => (a x).first) u.snd.snd.snd.fst u.snd.snd.snd.snd.fst u.snd.snd.snd.snd.snd

theorem normal_writer (u : Computes s (fun x => (v x).code)) {w : ∀ x, Skin (v x).I}
    (a : Computes s (fun x => (v x).directionCode (w x))) :
    VecQ s (fun x => (v x).direction (w x)) :=
  ((frame_time (v:=v) u).read (a:=fun x => (v x).query (w x)) a).change
    fun x => congrArg vcode ((v x).read_ok (w x))

#print axioms normal_writer
end TriangleTree.Book.Jacket.Repaired.Short.Writer
end
