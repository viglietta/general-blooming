import DividerReach
import DividerPoseSafeTogether
import SourceTable

noncomputable section
namespace FreeNet.Distributed.Twelve
open SaddleMount SaddleMount.GuardChord SaddlePolygon
open scoped Classical
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 512

variable {n : ℕ} {I : SingleCut.Instance n} {r : ℝ}

namespace Front
open Bridge Complexity
variable {D : ℝ} (Z : Scheme I) (S : Scale I r D)

theorem characterization (hD : RoomFor I D) (strict : Bool) :
    Reachable Z S strict ↔ I.canReverse :=
  ⟨only_if Z S hD,fun yes => achievable Z S (path Z S yes)
    (fun _ h _ _ ne _ a _ b => disjoint Z S h ne a b)⟩

structure Device (I : SingleCut.Instance n) where
  plan : Scheme I
  r : ℝ
  D : ℝ
  hD : RoomFor I D
  scale : Scale I r D

theorem devices (I : SingleCut.Instance n) {ε : ℝ} (h : 0 < ε) :
    ∃ M : Device I, 0 < M.r ∧ M.r < ε := by
  obtain ⟨Z⟩ := scheme I
  obtain ⟨d,b⟩ := adequate I
  obtain ⟨x,f,g,s⟩ := choose_scale I (show 1 ≤ d by linarith only [b.large]) h
  exact ⟨⟨Z,x,d,b,s⟩,f,g⟩

def machine (I : SingleCut.Instance n) := (devices I zero_lt_one).choose

def Device.possible (M : Device I) (strict : Bool) := Reachable M.plan M.scale strict

theorem Device.iff (M : Device I) (strict : Bool) :
    M.possible strict ↔ I.canReverse :=
  characterization M.plan M.scale M.hD strict

def instances (strict : Bool) (i : NCLWord.Input) := (machine i.2).possible strict

def language (strict : Bool) := Source.Wire.recorded (instances strict)

theorem specification (strict : Bool) (i : NCLWord.Input) :
    instances strict i ↔ i.2.canReverse := (machine i.2).iff strict

theorem complete (strict : Bool) :
    TapeSpace.InPSPACE (language strict) ∧
    (∀ A, TapeSpace.InPSPACE A → PolyRed A (language strict)) ∧
    ∀ i : NCLWord.Input, ∀ M : Device i.2,
      (∀ b, 3 ≤ (M.plan.board M.scale).sides b ∧ (M.plan.board M.scale).sides b ≤ 12) ∧
      (language strict (Source.Wire.wiring i.2) ↔ M.possible strict) := by
  obtain ⟨x,y⟩ := Source.Table.complete _ (specification strict)
  refine ⟨x,y,fun i M => ⟨?_,(Source.Wire.recorded_iff i.2 _ (specification strict)).trans
      (M.iff strict).symm⟩⟩
  intro b
  obtain ⟨lo,hi⟩ := (M.plan.board M.scale).sizes b
  exact ⟨lo,hi.trans (M.plan.costs b).2⟩

#print axioms characterization
#print axioms complete
end Front
end FreeNet.Distributed.Twelve
