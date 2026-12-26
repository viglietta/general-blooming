import GridIndexedMeta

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
set_option maxHeartbeats 210000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 100000
open FreeNet.Distributed.Twelve.ShellScale.Code
open Serial (code Listed)
open Blade.Joint (Corner)
open Bridge.GateInit
open Development
open Bridge
variable {X : Type} {s : X → Word}
variable {v : X → Source}
variable {t : ∀ x, Piece (v x).I}

def jobs {k : ℕ} (J : SingleCut.Instance k) := (Serial.list (Tag J)).map (piece J)

theorem jobs_all {k : ℕ} (J : SingleCut.Instance k) (p : Piece J) : p ∈ jobs J :=
  List.mem_map.mpr ⟨Output.tag J p,Serial.total _,(numbering J).right_inv _⟩

abbrev Tagged (s : X → Word) (v : X → Source) (t : ∀ x, Piece (v x).I) :=
  Computes s (fun x => Serial.code (Output.tag (v x).I (t x)))

theorem tagged_piece {i : ∀ x, Tag (v x).I}
    (a : Computes s (fun x => code (i x))) :
    Tagged s v (fun x => piece (v x).I (i x)) :=
  a.change fun x => congrArg Serial.code ((numbering (v x).I).left_inv (i x)).symm

theorem FlagQ.choice {d : X → Bool} (a : FlagQ s d) {p q : X → Word}
    (h : Computes s p) (j : Computes s q) : Computes s (fun x => if d x then p x else q x) := by
  apply (a.choose h j).change
  intro x
  simp only [List.headD_cons]
  rfl

namespace SourceQ

theorem next (u : SourceQ s v) (a : Tagged s v t) :
    Tagged s v (fun x => prev (v x).I (t x)) := by
  let z := fun x => (⟨x,Output.tag (v x).I (t x)⟩ : Sigma (fun x => Tag (v x).I))
  have p := (Address.drawing u.word).above.lift z ((Computes.source s).pair a)
  apply p.change
  intro x
  exact congrArg Serial.code (prev_tag (v x).I (t x)).symm

theorem info_at (u : SourceQ s v) (a : Tagged s v t) :
    Computes s (fun x => (v x).metaWord (t x)) := by
  let z := fun x => (⟨x,Output.tag (v x).I (t x)⟩ : Sigma (fun x => Tag (v x).I))
  apply (u.info.lift z ((Computes.source s).pair a)).change
  intro x
  exact congrArg (v x).metaWord ((numbering (v x).I).right_inv (t x))

theorem at_corner (u : SourceQ s v) (a : Tagged s v t) (c : Corner) :
    IDQ s v (fun x => pieceIDs (v x).I (t x) c) := by
  let z := fun x => (⟨x,Output.tag (v x).I (t x)⟩ : Sigma (fun x => Tag (v x).I))
  apply u.id
  apply ((Address.face_names u.word c).lift z ((Computes.source s).pair a)).change
  intro x
  exact congrArg (fun p => Serial.code (pieceIDs (v x).I p c)) ((numbering (v x).I).right_inv (t x))

theorem header (u : SourceQ s v) (a : Tagged s v t) :
    Computes s (fun x => (v x).header (t x)) := by
  have q := u.info_at a
  have i : FlagQ s (fun x => Source.high (slot (v x).I (t x))) := q.snd.snd.fst
  have p := u.at_corner a .apex
  have l := u.at_corner a .lo
  have h := u.at_corner a .hi
  have m : IDQ s v (fun x => secondID (v x).I (t x)) := by
    apply (i.choice l h).change
    intro x
    simp only [secondID]
    rcases slots (v x).I (t x) with e|e <;> simp only [e,Source.high,reduceCtorEq,ite_false,ite_true,
      Bool.false_eq_true]
  have r : IDQ s v (fun x => pick (v x).I (t x)) := by
    apply (i.choice h l).change
    intro x
    simp only [pick]
    rcases slots (v x).I (t x) with e|e <;> simp only [e,Source.high,ite_false,ite_true,Bool.false_eq_true]
  exact q.snd.fst.pair (p.pair (m.pair r))

theorem record (u : SourceQ s v) (a : Tagged s v t) (k : ℕ) :
    Computes s (fun x => (v x).record k (t x)) := by
  induction k generalizing t with
  | zero => exact (u.info_at a).snd.snd.snd
  | succ k ih =>
    have q := u.info_at a
    exact q.snd.snd.snd.pair (q.fst.pair ((u.header a).pair (ih (u.next a))))

theorem ask (u : SourceQ s v) (a : Tagged s v t) :
    Computes s (fun x => (v x).ask (t x)) :=
  (u.header a).pair (u.record a 17)

theorem tasks (u : SourceQ s v) :
    Computes s (fun x => FiniteDrawing.Binary.pack (v x).ask (jobs (v x).I)) := by
  let c := Serial.labels (fun x => Tag (v x).I)
  have l := Output.all u.word u.policy (Output.borders u.word)
  have a := tagged_piece (v:=fun y : Sigma (fun x => Tag (v x).I) => v y.1) (i:=fun y => y.2)
    (Computes.inner s c)
  exact each (l:=fun x => Serial.list (Tag (v x).I)) (f:=c) (j:=fun x => (v x).ask)
    (fun x => piece (v x).I) l.words ((u.weaken c).ask a)

#print axioms tasks
end SourceQ
end TriangleTree.Book.Jacket.Repaired.Short.Writer
end
