import GridIndexedSignal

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
set_option maxHeartbeats 155000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 100000

namespace Source
variable (v : Source)
def header (t : Piece v.I) := pairWords [firstCover v.I t] (pairWords (v.idcode (firstID v.I t))
  (pairWords (v.idcode (secondID v.I t)) (v.idcode (pick v.I t))))
def record : ℕ → Piece v.I → Word
  | 0,t => v.loccode (v.loc t)
  | k+1,t => pairWords (v.loccode (v.loc t)) (pairWords [decide (depth v.I t = 0)]
      (pairWords (v.header t) (record k (prev v.I t))))
end Source

variable {X : Type} {s : X → Word} {v : X → Source}
variable {t : ∀ x, Piece (v x).I} {i j : ∀ x, Identifier (v x).I} {D : ∀ x, Stamp (v x).I}

abbrev IDQ (s : X → Word) (v : X → Source) (i : ∀ x, Identifier (v x).I) :=
  Computes s (fun x => (v x).idcode (i x))

abbrev FlagQ (s : X → Word) (d : X → Bool) := Computes s (fun x => [d x])

structure StampQ (s : X → Word) (v : X → Source) (D : ∀ x, Stamp (v x).I) : Prop where
  point : ∀ {i}, IDQ s v i → ∀ b : Bool, VecQ s (fun x => (D x).P (b,i x))
  pin : ∀ {i}, IDQ s v i → VecQ s (fun x => (D x).pin (i x))
  plane : ∀ b : Bool, VecQ s (fun x => (D x).plane b)

variable {d : X → Bool} {p q : X → V}

theorem FlagQ.flip (d' : FlagQ s d) : FlagQ s (fun x => !(d x)) := by
  apply (d'.choose (Computes.const s [false]) (Computes.const s [true])).change
  intro x
  dsimp only; cases d x <;> rfl

theorem FlagQ.target (d' : FlagQ s d) (b : Bool) : FlagQ s (fun x => decide (b = d x)) := by
  cases b
  · exact d'.flip.change fun x => by dsimp only; cases d x <;> rfl
  exact d'.change fun x => by dsimp only; cases d x <;> rfl

theorem FlagQ.branch (d' : FlagQ s d) (a : VecQ s p) (b : VecQ s q) :
    VecQ s (fun x => if d x then p x else q x) := by
  apply (d'.choose a b).change
  intro x
  simp only [List.headD_cons,apply_ite vcode]
  rfl

theorem byTest {f : X → Prop} [DecidablePred f]
    (h : FlagQ s (fun x => decide (f x))) (a : VecQ s p) (b : VecQ s q) :
    VecQ s (fun x => if f x then p x else q x) := by
  apply (h.branch a b).change
  intro x
  simp only [decide_eq_true_eq]

theorem FlagQ.select (d' : FlagQ s d) {g : X → Bool → V}
    (h : ∀ b, VecQ s (fun x => g x b)) : VecQ s (fun x => g x (d x)) := by
  apply (d'.branch (h true) (h false)).change
  intro x
  dsimp only; cases d x <;> rfl

theorem IDQ.eq (a : IDQ s v i) (b : IDQ s v j) : FlagQ s (fun x => decide (i x = j x)) := by
  have u : Tally s (fun x => ((v x).r (false,i x)).val) := a.fst
  have w : Tally s (fun x => ((v x).r (false,j x)).val) := b.fst
  apply (u.asRat.eq w.asRat).change
  intro x
  simp only [Nat.cast_inj,Fin.val_inj,Equiv.apply_eq_iff_eq,
    Prod.mk.injEq,true_and]

theorem IDQ.address (a : IDQ s v i) (b : Bool) :
    Tally s (fun x => ((v x).r (b,i x)).val) := by
  cases b
  · exact a.fst
  exact a.snd

theorem IDQ.atTable (a : IDQ s v i) {u : ∀ x, Points (v x).I}
    (h : Table s (n:=fun x => (v x).size) (fun x => u x ∘ (v x).r.symm)) (b : Bool) :
    VecQ s (fun x => u x (b,i x)) := by
  apply (h.point (a:=fun x => (v x).r (b,i x)) (a.address b)).change
  intro x
  exact congrArg (fun a => vcode (u x a)) ((v x).r.symm_apply_apply (b,i x))

theorem FrameQ.put (f : FrameQ s v) {u : ∀ x, (v x).Loc}
    (z : Computes s (fun x => (v x).loccode (u x))) :
    StampQ s v (fun x => (v x).put (u x)) := by
  have h := f.signal (u:=u) z
  have a : IDQ s v (fun x => ((v x).ids (u x)).1) := z.snd.snd.fst
  have b : IDQ s v (fun x => ((v x).ids (u x)).2) := z.snd.snd.snd
  constructor
  · intro i w c
    exact w.atTable (u:=fun x => (v x).point) f.base c
  · intro i w
    exact byTest (w.eq a) h.fst.fst (byTest (w.eq b) h.fst.snd h.snd.fst)
  intro c
  cases c
  · exact h.snd.snd.fst
  exact h.snd.snd.snd

theorem FrameQ.seed (f : FrameQ s v)
    (z : Computes s (fun x => (v x).loccode ((v x).loc (t x)))) :
    StampQ s v (fun x => Short.seed (v x).I (v x).grid (v x).bits (v x).west (v x).east (t x)) := by
  have eq : (fun x => Short.seed (v x).I (v x).grid (v x).bits (v x).west (v x).east (t x)) =
      (fun x => (v x).put ((v x).loc (t x))) := funext fun x => ((v x).put_seed (t x)).symm
  rw [eq]
  exact f.put (u:=fun x => (v x).loc (t x)) z

#print axioms FrameQ.seed
end TriangleTree.Book.Jacket.Repaired.Short.Writer
end
