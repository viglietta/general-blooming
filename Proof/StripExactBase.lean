import StripExactTrail
import StripExactPose

noncomputable section
namespace PairedInteger.Strip
open Complexity FreeNet.Distributed FreeNet.Distributed.Twelve
open FreeNet.Distributed.Twelve.ShellScale.Code FreeNet.Distributed.Twelve.ShellScale.Schedule
open FreeNet.Distributed.DividerTree (Support)
open SaddleMount.Strip.Source (wire sourceRadius explicit_scale radial_spec)
open SaddleMount.Strip.Source.Station (Chart sign)
open FiniteDrawing.Compile.Serial (Computes)
open scoped Classical
set_option maxHeartbeats 350000
set_option synthInstance.maxSize 512

variable {X : Type} {s : X → Word} {n : X → ℕ} {I : ∀ x, SingleCut.Instance (n x)}
    {i : ∀ x, Fin (groups (I x))} {j : X → ℕ} {b : ∀ x, Support (groups (I x))}
    {t : ∀ x, Tile (I x)} (a : Start s I)

def point {m : ℕ} (I : SingleCut.Instance m) (t : Tile I) (j : ℕ) :=
  Sum.elim (fun z => (explicit_scale I).leftChain.onto (sourceRadius (wire I))
    ((view I (.inl z)).atNum j)) (fun y => bladeVertex I y j) t

theorem point_spec {m : ℕ} (I : SingleCut.Instance m) (i : Tile I) (j : ℕ) :
    SaddleKin.coords (point I i j) = (build I).spatial (explicit_scale I) (initial I) i
      ((view I i).atNum j) := by
  cases i <;> rfl

namespace Start
include a
theorem leftTrack : ReadChain s (fun x => (explicit_scale (I x)).leftChain) := by
  refine ReadChain.data false (fun x => ?_) a.width.sourceRadius
    (Count.sub (addressBook a).rows.card (Count.const s 1))
  constructor
  · rw [radial_spec]; rfl
  · rw [radial_spec,show (sign false:ℝ) = 1 by simp [sign]]; rfl

theorem rightTrack : ReadChain s (fun x => (explicit_scale (I x)).rightChain) := by
  refine ReadChain.data true (fun x => ?_) a.width.sourceRadius
    (Count.sub (addressBook a).cols.card (Count.const s 1))
  constructor
  · rw [radial_spec]; rfl
  · rw [radial_spec,show (sign true:ℝ) = -1 by simp [sign]]; rfl

theorem hub :
    XY s (fun x => (build (I x)).supportStart (explicit_scale (I x)) none) ∧
    ReadTrail s (fun x => (build (I x)).supportRun (explicit_scale (I x)) none) := by
  have t := Tally.const s 0
  let S := fun x => explicit_scale (I x)
  let o := fun x => ranking (I x)
  have l := a.leftTrack.runTo false t ((addressBook a).rowStop o S t)
  have r := a.rightTrack.runTo true t ((addressBook a).colStop o S t)
  exact ⟨ReadChain.tip s false,((ReadTrail.one (ReadChain.tip s true)).join r.reverse).join l⟩

theorem wing (d : Bool) (p : Tally s (fun x => (i x).val)) :
    XY s (fun x => (build (I x)).supportStart (explicit_scale (I x)) (some (d,i x))) ∧
    ReadTrail s (fun x => (build (I x)).supportRun (explicit_scale (I x)) (some (d,i x))) := by
  let S := fun x => explicit_scale (I x)
  let o := fun x => ranking (I x)
  have z := addressBook a
  have u := p.add (Tally.const s 1)
  cases d
  · have m := z.rowMark o i p
    exact ⟨a.leftTrack.cutEntry false m,a.leftTrack.around false m (z.rowStop o S u)⟩
  have m := z.colMark o i p
  exact ⟨a.rightTrack.cutEntry true m,a.rightTrack.around true m (z.colStop o S u)⟩

omit a in
theorem ringRead (b : ∀ x, Support (groups (I x)))
    (u : XY s (fun x => (build (I x)).supportStart (explicit_scale (I x)) (b x)) ∧
    ReadTrail s (fun x => (build (I x)).supportRun (explicit_scale (I x)) (b x)))
    (w : Tally s j) : XY s (fun x => (view (I x) (.inl (b x))).atNum (j x)) :=
  u.2.cycle u.1 (fun x => (build (I x)).supportLoop (explicit_scale (I x)) (b x))
    (fun x => (build (I x)).supportHead_eq (explicit_scale (I x)) (b x)) w

theorem outline (e : Computes s (fun x => Serial.code (b x))) (w : Tally s j) :
    XY s (fun x => (view (I x) (.inl (b x))).atNum (j x)) := by
  let B := fun x => Bool × Fin (groups (I x))
  let W := fun x (q : Support (groups (I x))) => (view (I x) (.inl q)).atNum (j x)
  suffices u : XY s (fun x => W x (Serial.opt.symm (Serial.opt (b x)))) by
    simpa only [Equiv.symm_apply_apply] using u
  apply XY.sumCases (A:=B) (B:=fun _ => Fin 1) (v:=fun x => Serial.opt (b x)) e
    (fun x q => W x (Serial.opt.symm q))
  · let c := Serial.labels B
    have d : Computes (Computes.extend s c)
        (fun y => pairWords [y.2.1] (Bridge.Emit.ones y.2.2.val)) := Computes.inner s c
    have h := a.lift Sigma.fst (Computes.outer s c)
    have r (v : Bool) := ringRead (I:=fun y : Sigma B => I y.1)
      (fun y => some (v,y.2.2)) (h.wing v (i:=fun y => y.2.2) d.snd) (w.weaken c)
    have z := XY.branch (Flag.bit (b:=fun y : Sigma B => y.2.1) d.fst) (r true) (r false)
    exact ⟨z.x.change (by rintro ⟨x,⟨(_|_),i⟩⟩ <;> rfl),
      z.y.change (by rintro ⟨x,⟨(_|_),i⟩⟩ <;> rfl)⟩
  let c := Serial.labels (fun _ : X => Fin 1)
  exact ringRead (I:=fun y : Σ _ : X, Fin 1 => I y.1) (fun _ => none)
    (a.lift Sigma.fst (Computes.outer s c)).hub (w.weaken c)

theorem panel (e : Computes s (fun x => Serial.code (b x))) (w : Tally s j) :
    Solid s (fun x => point (I x) (.inl (b x)) (j x)) := by
  have p := a.outline (b:=b) e w
  have u := ((Exact.one s).div a.leftTrack.width).neg
  have x := u.mul p.y
  have y := u.mul p.x
  exact ⟨x,y,((Exact.one s).div (a.radius.pow 3)).add ((a.radius.pow 10).mul (x.sub y))⟩

theorem tile (e : Computes s (fun x => Serial.code (t x))) (w : Tally s j) :
    Solid s (fun x => point (I x) (t x) (j x)) := by
  let A := fun x => Support (groups (I x))
  let B := fun x => Blade (I x)
  apply Solid.sumCases (A:=A) (B:=B) (v:=t) e (fun x z => point (I x) z (j x))
  · let c := Serial.labels A
    have v := (a.lift Sigma.fst (Computes.outer s c)).panel (b:=fun y => y.2)
      (Computes.inner s c) (w.weaken c)
    exact v
  let c := Serial.labels B
  have v := (a.lift Sigma.fst (Computes.outer s c)).blade (b:=fun y => y.2)
    (Computes.inner s c) (w.weaken c)
  simpa only [point,Sum.elim_inr] using v

#print axioms tile
end Start
end PairedInteger.Strip
end
