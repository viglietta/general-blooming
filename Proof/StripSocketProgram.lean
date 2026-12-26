import StripSocketWriter

noncomputable section
namespace PairedInteger.Strip
open FreeNet.Distributed FreeNet.Distributed.Twelve
open FreeNet.Distributed.Twelve.ShellScale.Code FreeNet.Distributed.Twelve.ShellScale.Schedule
open SaddleMount.Strip.Source (explicit_scale)
open SaddleMount.EffectivePlane (lift R)
open scoped Classical
set_option maxHeartbeats 300000
set_option synthInstance.maxSize 512

open SaddleMount.ExplicitNormal (dot)
open SaddleMount.EffectivePlane (Plane)
open SaddleMount.Strip (value)

open SaddleMount.EffectivePlane (cross inner lift_dot)
open SaddleMount.EffectivePlane (det)
open SaddleMount.ExplicitNormal (dot_comm dot_sub dot_scale)
open SaddleMount.Strip (value)
open SaddleMount.Strip.Source (Z wire sourceRadius radial radial_spec)
open SaddleMount.Strip.Source.Station (supportRaw_eq)

open Complexity
open FiniteDrawing.Compile.Serial (Computes)
open SaddleMount.Strip.Source (explicit_scale)

variable {X : Type} {s : X → Word}

open FiniteDrawing.Binary (pack)
open SaddleMount.Strip.Source (wire)
open SaddleMount.Strip.Source (rootPlane)
open SaddleMount.EffectivePlane (meet rear)
open Socket

open SaddleMount.Strip.Source
open SaddleMount.Strip.Source.Station (base)

variable {m : ℕ} (J : SingleCut.Instance m)

def allData (j : ℕ) := pairWords (nominal J)
  (pairWords (supportCode (wire J) (FreeNet.Distributed.Twelve.size J) (extra J j))
    (pack (fun b => pairFile (socket J b) (accuracy J j)) (Serial.list (Blade J))))

theorem cost_all {n : X → ℕ} {I : ∀ i, SingleCut.Instance (n i)} {j : X → ℕ}
    (h : Start s I) (d : Computes s (fun i => FreeNet.Source.Wire.wiring (I i))) (u : Tally s j) :
    Computes s (fun i => allData (I i) (j i)) :=
  h.file.pair ((from_data (F:=I) d (h.extra_time u)).pair (h.table_time u))

theorem data_cost : Computes src (fun i => allData i.1.2 i.2) :=
  cost_all (s:=src) (n:=fun i => i.1.1) (I:=fun i => i.1.2) (j:=Prod.snd)
    (Computes.source src).fst data_time (Computes.source src).snd

def Components (j : ℕ) : Prop :=
  let r := sourceRadius (wire J)
  let s := radial (wire J)
  let S := explicit_scale J
  let k := accuracy J j
  let M := FreeNet.Distributed.Twelve.size J
  ApproxRoot r k (rootBits k) (base s k) ∧
  SaddleMount.Strip.Source.Order.Rendered (M:=M) r false ((build J).rowCuts S) s k ∧
  SaddleMount.Strip.Source.Order.Rendered (M:=M) r true ((build J).colCuts S) s k ∧
  (∀ i : Tile J, 3 ≤ sideCount J i ∧ sideCount J i ≤ 12) ∧
  (∀ i : Tile J, i ≠ Scheme.root J →
    (build J).link (parent J i) i ∧
    (sides J i).1 < sideCount J (parent J i) ∧ (sides J i).2 < sideCount J i ∧
    same (edge J (parent J i) (sides J i).1) (edge J i (sides J i).2)) ∧
  ∀ b : Blade J, Precise k j (socket J b)

theorem components (j : ℕ) : Components J j := by
  obtain ⟨u,v,w⟩ := SaddleMount.Strip.Source.Order.rendered (build J) (extra J j)
  rw [SaddleMount.Strip.Source.Order.canonical] at v w
  exact ⟨u,v,w,sizes J,incidence J,simultaneous J j⟩

theorem socket_program :
    ∃ u : Word → Word, PolyTime u ∧ ∀ {m : ℕ} (J : SingleCut.Instance m) (j : ℕ),
      u (pairWords (Bridge.NCLWord.encode J) (Bridge.Emit.ones j)) = allData J j ∧
        Components J j := by
  obtain ⟨u,h,v⟩ := data_cost
  exact ⟨u,h,fun {m} J j => ⟨v (⟨m,J⟩,j),components J j⟩⟩

#print axioms socket_program
end PairedInteger.Strip
end
