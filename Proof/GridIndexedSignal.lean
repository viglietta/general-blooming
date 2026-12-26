import GridIndexedWriter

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
set_option maxHeartbeats 130000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 100000
open TriangleTree.Balance.Zigzag (Cut)

structure Signal where
  left : V
  right : V
  other : V
  top : V
  bottom : V

def signalCode (z : Signal) := pairWords (ecode (z.left,z.right))
  (pairWords (vcode z.other) (ecode (z.top,z.bottom)))

def armSignal {α : Type} (t : Panel α) : Signal :=
  ⟨t.along.bd,t.off.ac,t.along.ac,t.off.ab,t.off.cd⟩

namespace Source
variable (v : Source)
def capSignal (b : Bool) : Signal :=
  ⟨(v.pin false b).ac,(v.pin true b).ac,(v.pin false b).bd,(v.pin false b).ab,(v.pin false b).cd⟩

def signals (b : Bool) := v.capSignal b :: (v.side b).map armSignal

theorem signal_length (b : Bool) : (v.signals b).length = count v.I b - 1 + 1 := by
  simp only [signals,side,panels,← Wing.Zig.list_eq,paths,Wing.Zig.line,List.length_cons,
    List.length_map,List.length_finRange]

structure Loc (v : Source) where
  b : Bool
  j : Option (Cut (count v.I b))

def center (b : Bool) : v.Loc := ⟨b,none⟩
def branch (b : Bool) (j : Cut (count v.I b)) : v.Loc := ⟨b,some j⟩
def loc : Piece v.I → v.Loc
  | .inr (.inl (.wing j)) => v.branch false j
  | .inr (.inr (.wing j)) => v.branch true j
  | .inr (.inr _) => v.center true
  | _ => v.center false

def idx (u : v.Loc) : Fin (v.signals u.b).length :=
  ⟨u.j.elim 0 (fun j => j.val + 1),by
    rw [signal_length]
    cases u with
    | mk b j =>
      cases j with
      | none => exact Nat.zero_lt_succ _
      | some a => exact Nat.succ_lt_succ a.isLt⟩

def signal (u : v.Loc) := (v.signals u.b).get (v.idx u)

def ids (u : v.Loc) : Identifier v.I × Identifier v.I :=
  u.j.elim (lowID v.I,highID v.I) fun j =>
    let w := Wing.Zig.window (rail v.I u.b) j
    (w.a.2,w.b.2)

def put (u : v.Loc) : Stamp v.I :=
  let z := v.signal u
  ⟨v.point,fun i => if i = (v.ids u).1 then z.left else if i = (v.ids u).2 then z.right else z.other,
    fun c => if c then z.bottom else z.top⟩

theorem arm_signal (b : Bool) (j : Cut (count v.I b)) :
    v.signal (v.branch b j) = armSignal (wingPanel v.I v.grid v.bits v.west v.east b j) := by
  simp only [signal,branch,idx,signals,side,panels,← Wing.Zig.list_eq,Option.elim,
    List.get_eq_getElem,List.getElem_cons_succ,List.getElem_map,List.getElem_finRange,wingPanel]
  rfl

theorem put_branch (b : Bool) (j : Cut (count v.I b)) :
    v.put (v.branch b j) = arm v.I v.point (wingPanel v.I v.grid v.bits v.west v.east b j) := by
  unfold put
  rw [arm_signal]
  simp only [arm,ids,branch,Option.elim,(arm_eq v.I v.grid v.bits v.west v.east b j).2]
  rfl

theorem put_center (b : Bool) :
    v.put (v.center b) = cap v.I v.grid v.bits v.west v.east b := by
  have h : v.signal (v.center b) = v.capSignal b := by
    simp only [signal,signals,idx,center,Option.elim,List.get_eq_getElem,List.getElem_cons_zero]
  unfold put
  rw [h]
  rfl

theorem put_seed (t : Piece v.I) : v.put (v.loc t) = seed v.I v.grid v.bits v.west v.east t := by
  rcases t with _|(i|j)
  · exact v.put_center false
  · cases i with
    | wing j => exact v.put_branch false j
    | _ => exact v.put_center false
  cases j with
  | wing j => exact v.put_branch true j
  | _ => exact v.put_center true

def idcode (i : Identifier v.I) :=
  pairWords (ones (v.r (false,i)).val) (ones (v.r (true,i)).val)
def loccode (u : v.Loc) := pairWords [u.b] (pairWords (ones (v.idx u).val)
  (pairWords (v.idcode (v.ids u).1) (v.idcode (v.ids u).2)))
end Source

variable {X : Type} {s : X → Word} {v : X → Source}

theorem side_signals {n : X → ℕ} {l : ∀ x, List (Panel (Fin (n x)))}
    (r : Computes s (fun x => FiniteDrawing.Binary.pack PathList.panelCode (l x))) :
    Computes s (fun x => FiniteDrawing.Binary.pack signalCode ((l x).map armSignal)) := by
  let c := fun x => PathList.panelCode (n:=n x)
  have h : PanelQ (Computes.extend s c) (n:=fun y => n y.1) (fun y => y.2) := Computes.inner s c
  have a : BoundaryQ (Computes.extend s c) (fun y => y.2.along) := h.snd.snd.snd
  have d : BoundaryQ (Computes.extend s c) (fun y => y.2.off) := h.snd.snd.fst
  have z : Computes (Computes.extend s c) (fun y => signalCode (armSignal y.2)) :=
    (a.bd.pair d.ac).pair (a.ac.pair (d.ab.pair d.cd))
  exact each (f:=c) (l:=l) (j:=fun _ => signalCode) (fun _ => armSignal) r z

theorem cap_time {a b : X → Boundary} (p : BoundaryQ s a) (q : BoundaryQ s b) :
    Computes s (fun x => signalCode ⟨(a x).ac,(b x).ac,(a x).bd,(a x).ab,(a x).cd⟩) :=
  (p.ac.pair q.ac).pair (p.bd.pair (p.ab.pair p.cd))

theorem cons_signals {a : X → Signal} {l : X → List Signal}
    (u : Computes s (fun x => signalCode (a x)))
    (w : Computes s (fun x => FiniteDrawing.Binary.pack signalCode (l x))) :
    Computes s (fun x => FiniteDrawing.Binary.pack signalCode (a x :: l x)) := u.pair w

theorem Source.mapped_signal (v : Source) (b : Bool) :
    (v.mapped b).map armSignal = (v.side b).map armSignal := by
  rw [Source.mapped,List.map_map]
  apply List.map_congr_left; intro _ _; rfl

theorem FrameQ.signals (f : FrameQ s v) (b : Bool) :
    Computes s (fun x => FiniteDrawing.Binary.pack signalCode ((v x).signals b)) := by
  have z := side_signals (l:=fun x => (v x).mapped b) (f.panels b)
  apply cons_signals (a:=fun x => (v x).capSignal b) (l:=fun x => ((v x).side b).map armSignal)
  · exact cap_time (f.pin false b) (f.pin true b)
  exact z.change fun x => congrArg (FiniteDrawing.Binary.pack signalCode) ((v x).mapped_signal b)

theorem FrameQ.signal (f : FrameQ s v) {u : ∀ x, (v x).Loc}
    (z : Computes s (fun x => (v x).loccode (u x))) :
    Computes s (fun x => signalCode ((v x).signal (u x))) := by
  have r : Computes s (fun x => FiniteDrawing.Binary.pack signalCode ((v x).signals (u x).b)) := by
    apply (z.fst.choose (f.signals true) (f.signals false)).change
    intro x
    simp only [List.headD_cons]
    cases (u x).b <;> rfl
  exact packedEntry (i:=fun x => (v x).idx (u x)) r z.snd.fst

#print axioms FrameQ.signal
#print axioms Source.put_seed
end TriangleTree.Book.Jacket.Repaired.Short.Writer
end
