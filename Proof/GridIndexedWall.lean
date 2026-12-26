import GridIndexedProgram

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

theorem FlagQ.swap {r b : X → Bool} (u : FlagQ s r) (h : FlagQ s b) :
    FlagQ s (fun x => exchange (r x) (b x)) := by
  apply (u.choice h.flip h).change
  intro x
  simp only [exchange]
  split <;> rfl

variable {w : ∀ x, Wall (v x).I}
structure WallQ (s : X → Word) (v : X → Source) (w : ∀ x, Wall (v x).I) : Prop where
  tag : Tagged s v (fun x => owner (v x).I (w x))
  mounted : FlagQ s (fun x => Repaired.mounted (v x).I (w x))
  flip : FlagQ s (fun x => Repaired.flip (v x).I (w x))
  ends : ∀ b, Computes s (fun x => code (endID (v x).I (w x) b))

namespace SourceQ

theorem flip_read :
    Address.Read (A:=fun x => Outer (v x).I) s (fun x i => [switchSide (v x).I i]) := by
  refine Address.either (A:=fun x => Fans (v x).I ⊕ (A (v x).I ⊕ B (v x).I))
    (B:=fun x => BorderL (v x).I ⊕ BorderR (v x).I) (s:=s) _ ?_ ?_
  · exact Address.either (A:=fun x => Fans (v x).I) (B:=fun x => A (v x).I ⊕ B (v x).I)
      (s:=s) _ (Computes.const _ [false]) (Computes.const _ [true])
  refine Address.either (A:=fun x => BorderL (v x).I) (B:=fun x => BorderR (v x).I)
    (s:=s) _ ?_ ?_
  · refine Address.either (A:=fun x => Fin (count (v x).I false)) (B:=fun _ => Unit ⊕ Bool)
      (s:=s) _ (Computes.const _ [false]) ?_
    refine Address.either (A:=fun _ => Unit) (B:=fun _ => Bool) (s:=s) _
      (Computes.const _ [true]) ?_
    let c := Serial.labels (fun _ : X => Bool)
    have a : FlagQ (Computes.extend s c) (fun y => y.2) := Computes.inner s c
    exact a.flip
  refine Address.either (A:=fun x => Fin (count (v x).I true)) (B:=fun _ => Bool)
    (s:=s) _ (Computes.const _ [false]) ?_
  exact Computes.inner s (Serial.labels (fun _ : X => Bool))

theorem bridge (u : SourceQ s v) : WallQ s v (fun _ => none) := by
  refine ⟨?_,Computes.const _ [false],Computes.const _ [false],Address.end_bridge u.word⟩
  exact (Computes.const s [true,true,true,true]).change fun x => (Address.cap_code (v x).I true).symm

theorem strip (u : SourceQ s v) {p : ∀ x, Outer (v x).I}
    (a : Computes s (fun x => code (p x))) : WallQ s v (fun x => some (p x)) := by
  let f := fun x => (⟨x,p x⟩ : Sigma (fun x => Outer (v x).I))
  have d := (Computes.source s).pair a
  have m := (Address.direction u.word u.policy).lift f d
  refine ⟨?_,m,(flip_read (s:=s) (v:=v)).lift f d,fun b => (Address.rim u.word u.policy b).lift f d⟩
  have z := (Address.port u.word u.policy).lift f d
  have r := z.map (Bridge.Emit.tail_poly polyTime_id)
  apply (m.choose r (r.map (Bridge.Emit.tail_poly polyTime_id))).change
  intro x
  change (if [(Cover.select (v x).I (p x)).1].headD false then
    (Address.branchCode (v x).I (p x)).tail else (Address.branchCode (v x).I (p x)).tail.tail)
      = Serial.code (Cover.select (v x).I (p x)).2
  unfold Address.branchCode Rim.port
  cases (Cover.select (v x).I (p x)).1 <;> rfl
end SourceQ

theorem WallQ.endpoint (z : WallQ s v w) {b : X → Bool} (a : FlagQ s b) :
    Computes s (fun x => code (endID (v x).I (w x) (b x))) :=
  SourceQ.on_bool a (F:=fun x c => code (endID (v x).I (w x) c)) z.ends

theorem WallQ.left (z : WallQ s v w) (u : SourceQ s v) :
    FlagQ s (fun x => leftFlag (v x).I (w x)) := by
  have d : FlagQ s (fun x => firstCover (v x).I (owner (v x).I (w x))) :=
    (u.info_at z.tag).snd.fst
  have o := u.id (i:=fun x => older (v x).I (w x)) (z.endpoint (z.flip.swap d).flip)
  exact o.eq (u.at_corner z.tag .apex)

theorem WallQ.flag (z : WallQ s v w) (u : SourceQ s v) {j : X → Fin 2}
    (a : Tally s (fun x => (j x).val)) :
    FlagQ s (fun x => Short.flag (v x).I (w x) (j x)) := by
  have d : FlagQ s (fun x => firstCover (v x).I (owner (v x).I (w x))) :=
    (u.info_at z.tag).snd.fst
  have e : FlagQ s (fun x => decide (j x = 0)) := by
    apply (Serial.sameNat a (Tally.const s 0)).change
    intro x
    exact congrArg (fun b => [b]) (decide_eq_decide.mpr ⟨fun p => Fin.ext p,fun p => congrArg Fin.val p⟩)
  have f := z.mounted.swap d
  apply (e.choice f.flip f).change
  intro x
  simp only [Short.flag,nearFlag,exchange,decide_eq_true_eq]
  cases firstCover (v x).I (owner (v x).I (w x)) <;> cases Repaired.mounted (v x).I (w x) <;>
    split <;> rfl

#print axioms WallQ.flag
#print axioms SourceQ.strip
end TriangleTree.Book.Jacket.Repaired.Short.Writer
end
