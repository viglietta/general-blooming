import GridIndexedSource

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
open TriangleTree.Balance.Zigzag (Cut)

namespace Source
variable (v : Source)

def high : Corner → Bool
  | .hi => true
  | _ => false

def metaWord (t : Piece v.I) :=
  pairWords [decide (depth v.I t = 0)] (pairWords [firstCover v.I t]
    (pairWords [high (slot v.I t)] (v.loccode (v.loc t))))

def flat (side stop cover high : Bool) := pairWords [stop] (pairWords [cover]
  (pairWords [high] (v.loccode (v.center side))))

def onBranch (b : Bool) (j : Cut (count v.I b)) :=
  pairWords [true] (pairWords [true] (pairWords [false] (v.loccode (v.branch b j))))

theorem fan_word (a : Fans v.I) :
    v.metaWord (.inl a) = v.flat false false true true := by
  rcases a with b|b <;> rfl

theorem spine_word (b : Bool) :
    v.metaWord (piece v.I (.inl (.inr (.inl b)))) = v.flat b true true true := by
  cases b <;> simp only [metaWord,piece,depth,localDepth,Clear.Order.Layout.spine,Nat.sub_self,decide_true] <;> rfl

theorem extra_left (b : Bool) :
    v.metaWord (piece v.I (.inr (.inl (.inr b)))) = v.flat false false true b := by
  cases b
  · rfl
  have h (n : ℕ) : (2*n+2)-(2*n+1) = 1 := by omega
  simp only [metaWord,piece,depth,localDepth,Clear.Order.Layout.decode,
    Clear.Order.Layout.extra,Clear.Order.Layout.upper,h]
  rfl

theorem extra_right (b : Bool) :
    v.metaWord (piece v.I (.inr (.inr (.inr b)))) = v.flat true false true true := by
  have h (n : ℕ) : (2*n+2)-(2*n) = 2 := by omega
  have k (n : ℕ) : (2*n+1)-(2*n) = 1 := by omega
  cases b <;> simp only [metaWord,piece,depth,localDepth,Clear.Order.Layout.decode,
    Clear.Order.Layout.extra,Clear.Order.Layout.upper,h,k] <;> rfl

end Source

namespace SourceQ

theorem flat (u : SourceQ s v) (side stop cover high : Bool) :
    Computes s (fun x => (v x).flat side stop cover high) :=
  let c := Computes.const s
  (c [stop]).pair ((c [cover]).pair ((c [high]).pair ((c [side]).pair ((c []).pair
    ((u.axis false).pair (u.axis true))))))

theorem branch (u : SourceQ s v) (b : Bool) {j : ∀ x, Cut (count (v x).I b)}
    (a : Tally s (fun x => (j x).val)) :
    Computes s (fun x => (v x).onBranch b (j x)) := by
  have one := Tally.const s 1
  have lo := (a.add one).half
  have hi := (u.size b).minus a.half
  have z : Tally s (fun x => Wing.Zig.kept (j x)) := a.even hi lo
  have w : Tally s (fun x => Wing.Zig.lost (j x)) := a.even lo hi
  let c := Computes.const s
  have p := u.id (i:=fun x => (rail (v x).I b false (Wing.Zig.kept (j x))).2) (u.rep_id b z)
  have q := u.id (i:=fun x => (rail (v x).I b false (Wing.Zig.lost (j x))).2) (u.rep_id b w)
  exact (c [true]).pair ((c [true]).pair ((c [false]).pair ((c [b]).pair ((a.add one).pair (p.pair q)))))

theorem on_bool {d : X → Bool} (u : FlagQ s d) {F : X → Bool → Word}
    (f : ∀ b, Computes s (fun x => F x b)) :
    Computes s (fun x => F x (d x)) := by
  apply (u.choose (f true) (f false)).change
  intro x
  cases d x <;> rfl

theorem body (u : SourceQ s v) :
    Address.Read (A:=fun x => Body (v x).I) s
      (fun x i => (v x).metaWord (piece (v x).I (.inl i))) := by
  refine Address.either (A:=fun x => Fans (v x).I) (B:=fun x => Supports (v x).I) (s:=s) _ ?_ ?_
  · apply ((u.flat false false true true).weaken (Serial.labels (fun x => Fans (v x).I))).change
    intro y
    exact ((v y.1).fan_word y.2).symm
  refine Address.either (A:=fun _ => Bool) (B:=fun x => Pages (v x).I) (s:=s) _ ?_ ?_
  · let c := Serial.labels (fun _ : X => Bool)
    have z : FlagQ (Computes.extend s c) (fun y => y.2) := Computes.inner s c
    apply (on_bool z (F:=fun y b => (v y.1).flat b true true true)
      (fun b => (u.flat b true true true).weaken c)).change
    intro y
    exact ((v y.1).spine_word y.2).symm
  refine Address.either (A:=fun x => RowPages (v x).I) (B:=fun x => ColPages (v x).I) (s:=s) _ ?_ ?_
  · let c := Serial.labels (fun x => RowPages (v x).I)
    exact (u.weaken c).branch false (j:=fun y => y.2) (Computes.inner s c)
  let c := Serial.labels (fun x => ColPages (v x).I)
  exact (u.weaken c).branch true (j:=fun y => y.2) (Computes.inner s c)

theorem edge (u : SourceQ s v) :
    Address.Read (A:=fun x => Output.Boundary (v x).I) s
      (fun x i => (v x).metaWord (piece (v x).I (.inr i))) := by
  refine Address.either (A:=fun x => RowEdge (v x).I) (B:=fun x => ColEdge (v x).I) (s:=s) _ ?_ ?_
  · refine Address.either (A:=fun x => Fin (count (v x).I false)) (B:=fun _ => Bool) (s:=s) _ ?_ ?_
    · exact (u.flat false false false false).weaken (Serial.labels (fun x => Fin (count (v x).I false)))
    let c := Serial.labels (fun _ : X => Bool)
    have z : FlagQ (Computes.extend s c) (fun y => y.2) := Computes.inner s c
    apply (on_bool z (F:=fun y b => (v y.1).flat false false true b)
      (fun b => (u.flat false false true b).weaken c)).change
    intro y
    exact ((v y.1).extra_left y.2).symm
  refine Address.either (A:=fun x => Fin (count (v x).I true)) (B:=fun _ => Bool) (s:=s) _ ?_ ?_
  · exact (u.flat true false false false).weaken (Serial.labels (fun x => Fin (count (v x).I true)))
  apply ((u.flat true false true true).weaken (Serial.labels (fun _ : X => Bool))).change
  intro y
  exact ((v y.1).extra_right y.2).symm

theorem info (u : SourceQ s v) :
    Address.Read (A:=fun x => Tag (v x).I) s
      (fun x i => (v x).metaWord (piece (v x).I i)) :=
  Address.either (A:=fun x => Body (v x).I) (B:=fun x => Output.Boundary (v x).I) (s:=s) _ u.body u.edge

#print axioms info
end SourceQ
end TriangleTree.Book.Jacket.Repaired.Short.Writer
end
