import StripTopologyBudget
import StripTopologyShifts
import StripPositiveReady

noncomputable section
namespace PairedInteger.Strip.Topology
open FreeNet.Distributed FreeNet.Distributed.Twelve
open FreeNet.Distributed.Twelve.ShellScale.Code FreeNet.Distributed.Twelve.ShellScale.Schedule
open SaddleMount.Strip.Source (explicit_scale)
open SaddleShell.DividerMotion
open scoped Classical
set_option maxHeartbeats 380000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 100000
variable {m : ℕ} {J : SingleCut.Instance m}
open Set Complexity SaddleShell
open SaddleMount.Strip.Source (wire sourceRadius sourceBits stations station_count)
open SaddleMount.EffectivePlane (lift)
open FiniteDrawing.Binary (pack)
open FiniteDrawing.Compile.Serial (Computes)
open FreeNet.Distributed.DividerTree (Support)
open ShellScale (tiny)
open ShellScale.Local (Chart Gauge Reserved Parameters capacity)
open ShellScale.Rational (TripleCost RailBound)

open SaddleMount.Strip (parameter span)
open SaddleMount.Strip.Source (included crease crease_room)
open SaddleMount.Strip.Positive (Budget Setup Traced)
open ShellScale (tiny_pos tiny_anti tiny_le_one)
open Real

def targetBits (J : SingleCut.Instance m) (j : ℕ) :=
  travelBits J j + marginBits (digitsNeeded J) + reserveBits J + 8

def rimWidth (k : ℕ) := (span (parameter k) : ℝ)

section
variable {X : Type} {s : X → Word} {n : X → ℕ} {I : ∀ x, SingleCut.Instance (n x)} {j : X → ℕ}

theorem target_time (a : Start s I) (p : Tally s j) :
    Tally s (fun x => targetBits (I x) (j x)) := by
  have b : Tally s (fun x => digitsNeeded (I x)) := Tally.length a.file
  have t := ((Tally.const s 8).mul (((Tally.const s 12).mul b).add (Tally.const s 8))).add
    (Tally.const s 7)
  have r := (t.add ((Tally.const s 2).mul b)).add (Tally.const s 8)
  exact (((travel_time a p).add r).add (reserve_time a)).add (Tally.const s 8)

end

variable {j k : ℕ} {ε M : ℝ}

theorem target_budget (B : Setup (build J) (explicit_scale J) ε M)
    (d : ε ≤ tiny (targetBits J j)) (f : 10*box J ≤ M) (u : M ≤ 2^capacityBits J j) :
    Budget (build J) (explicit_scale J) ε M (tiny (reserveBits J)) :=
  accepted J j B.positive.le (d.trans (tiny_anti (by unfold targetBits; omega))) f u
    (tiny_pos _) le_rfl

theorem room_for_width {p k : ℕ} (h : p+8 ≤ k) :
    100*tiny k < tiny p := by
  have g : 100*tiny (p+8) < tiny p := by
    rw [tiny,tiny,pow_add]
    field_simp
    norm_num
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (tiny_anti h) (by norm_num)) g

namespace Assembly
variable {A : Assembly J}

theorem corners_located (h : ∀ i, Located J i (A.surface i) ε) : A.cornersNear ε := by
  intro i k
  obtain ⟨f,p⟩ := h i
  exact ⟨_,p k⟩

def Bent (A : Assembly J) (k : ℕ) :=
  ∀ i, (A.joint i).start ≤ 5*π/9 ∨ (A.joint i).start = included (crease k)

theorem shell_good (a : ∀ i, Located J i (A.surface i) ε) (h : A.Bent k)
    (D : Shifts A.blueprint (rimWidth k) (rimWidth k ^ 2))
    (d : ε ≤ tiny (targetBits J j)) (l : targetBits J j ≤ k) :
    ∃ μ, width μ = rimWidth k ∧ depth μ = rimWidth k ^ 2 ∧
      A.blueprint.Good μ (tiny (reserveBits J)) (arctan (2*rimWidth k)) := by
  have q : reserveBits J + 8 ≤ k := by unfold targetBits at l; omega
  have r : marginBits (digitsNeeded J) ≤ targetBits J j := by unfold targetBits; omega
  obtain ⟨μ,hμ,e,w,v⟩ := SaddleMount.Strip.scale k
  rw [one_div,inv_pow,←one_div] at e
  have pos : 0 < μ := hμ
  have sm : μ < tiny k := e
  have f : 100*μ < tiny (reserveBits J) :=
    (mul_lt_mul_of_pos_left sm (by norm_num)).trans (room_for_width q)
  have s : μ ∈ Ioo (0:ℝ) (1/100) := ⟨pos,by linarith only [f,tiny_le_one (reserveBits J)]⟩
  change width μ = rimWidth k at w
  have t : depth μ = rimWidth k ^ 2 := by rw [depth,w]
  refine ⟨μ,w,t,D.good w t s
    (fun i => (a i).margin s (sm.le.trans (tiny_anti (r.trans l))) (d.trans (tiny_anti r)))
    f le_rfl ?_⟩
  intro i
  change 4*rimWidth k < inset (A.joint i).start 1 1
  rcases h i with p|p
  · rw [←w]
    exact small_blade s ⟨(A.joint i).initial.1,p⟩
  rw [p]
  exact crease_room (by omega)

structure Built (A : Assembly J) (B : Setup (build J) (explicit_scale J) ε M)
    (j k : ℕ) where
  labels : ∀ i, Located J i (A.surface i) ε
  axis : ∀ i, i ≠ Scheme.root J → (A.joint i).frame = (B.F i).basis
  base : ∀ i, i ≠ Scheme.root J → (A.joint i).start = B.base i
  dock : ∀ P, (B.F (Scheme.root J)).basis ((A.surface (Scheme.root J)).frame.f P) =
    bridgeCoordinates ((A.surface (Scheme.root J)).side A.rootEdge) P
  bends : A.Bent k
  shift : Shifts A.blueprint (rimWidth k) (rimWidth k ^ 2)
  error : ε ≤ tiny (targetBits J j)
  lower : 10*box J ≤ M
  upper : M ≤ 2^capacityBits J j
  places : targetBits J j ≤ k

namespace Built
variable {B : Setup (build J) (explicit_scale J) ε M} (F : Built A B j k)

include F in
theorem aligned : A.Aligned B :=
  ⟨F.axis,F.base,A.traced (corners_located F.labels),F.dock⟩

include F in
theorem funds : Budget (build J) (explicit_scale J) ε M (tiny (reserveBits J)) :=
  target_budget B F.error F.lower F.upper

include F in
theorem shell :
    ∃ μ, width μ = rimWidth k ∧ depth μ = rimWidth k ^ 2 ∧
      ∃ g : A.blueprint.Good μ (tiny (reserveBits J)) (arctan (2*rimWidth k)),
      let X := A.routing.shell g (F.aligned.landing F.funds)
      Valid g.tree.solid g.tree.skin X.polygon ∧ X.layout.IsTree ∧ X.StrictDrawing ∧
      (∀ f, X.degree f ≤ 12) ∧
      Fintype.card X.layout.Face ≤ 14 * (1 + 2*groups J + Fintype.card (Blade J)) ∧
      (J.canReverse → ∀ rule, X.snapshot.data.Blooms rule) := by
  obtain ⟨μ,p,q,g⟩ := shell_good F.labels F.bends F.shift F.error F.places
  exact ⟨μ,p,q,g,F.aligned.ready F.funds g⟩

#print axioms shell
#print axioms target_time

end Built
end Assembly
end PairedInteger.Strip.Topology
end
