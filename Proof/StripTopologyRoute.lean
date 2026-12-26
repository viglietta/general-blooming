import StripTopologyReader
import StripSwingPath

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

theorem pin_eq {J : SingleCut.Instance m} (i : Tile J) :
    (pinIndex i).val = (sides J i).2 := by
  apply Nat.mod_eq_of_lt
  by_cases h : i = Scheme.root J
  · rw [sides,Paired.codes,dite_eq_right (not_not.mpr h)]
    exact lt_of_lt_of_le (by decide) (sizes J i).1
  exact (incidence J i h).2.2.1

theorem pin (a : Start s I) (t : Computes s (fun x => Serial.code (i x))) :
    Tally s (fun x => (pinIndex (i x)).val) :=
  (second (i:=i) a t).change fun _ => congrArg Bridge.Emit.ones (pin_eq _).symm

theorem level {r : X → Bool} (q : Computes s (fun x => [r x])) :
    Q s (fun x => layer (r x)) := by
  apply (q.choose (Q.const s 1) (Q.const s 0)).change
  intro x
  dsimp only
  cases r x <;> rfl

end Read

namespace Reader
variable (w : Reader s H) {r : X → Bool}
include w

theorem weaken {A : X → Type} (c : ∀ x, A x → Word) :
    Reader (Computes.extend s c) (fun y => H y.1) :=
  w.lift Sigma.fst (Computes.outer s c)

theorem vertex (t : Computes s (fun x => Serial.code (i x)))
    (q : Tally s (fun x => (v x).val)) (u : Computes s (fun x => [r x])) :
    VecQ s (fun x => (H x).pointAt (i x) (v x) (layer (r x))) :=
  w.point (i:=i) (v:=v) t q (Read.level u)

theorem pivot (t : Computes s (fun x => Serial.code (i x))) (q : Computes s (fun x => [r x])) :
    Computes s (fun x => hingeCode ((H x).pivot (r x) (i x))) :=
  (w.vertex (i:=i) (v:=fun x => pinIndex (i x)) t (Read.pin (i:=i) w.source t) q).pair
    ((w.base (i:=i) t).normal.pair ((w.base (i:=fun x => parent (I x) (i x))
      (Read.above (i:=i) w.source t)).normal))

theorem route (t : Computes s (fun x => Serial.code (i x))) (q : Computes s (fun x => [r x])) :
    Computes s (fun x => traceCode ((H x).route (r x) (i x))) := by
  let l := Serial.labels (fun x => Tile (I x))
  have h := (w.weaken l).pivot (i:=fun y => y.2) (r:=fun y => r y.1)
    (Computes.inner s l) (q.weaken l)
  have u := encodeMap (c:=l) (l:=fun x => Paired.steps (build (I x)) (i x))
    (fun x a => hingeCode ((H x).pivot (r x) a)) (Read.route (i:=i) w.source t) h
  simpa only [traceCode,Pattern.Coating.route,pack,List.map_map,Function.comp_def] using u

theorem follow {p : X → Vec} (t : Computes s (fun x => Serial.code (i x)))
    (q : Computes s (fun x => [r x])) (z : VecQ s p) :
    VecQ s (fun x => SaddleMount.Develop.applyPath ((H x).route (r x) (i x)) (p x)) :=
  z.follow (w.route (i:=i) t q)

#print axioms route
#print axioms follow
end Reader
end PairedInteger.Strip.Topology
end
