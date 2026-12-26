import DividerAssembly

noncomputable section
namespace FreeNet.Distributed.Twelve
open SaddleShell SaddleShell.DividerMotion SaddleShell.ActualFaces
open scoped Classical
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 512

variable {n : ℕ} {I : SingleCut.Instance n}

namespace Model
variable (B : Model I)

def Faithful : Prop := I.canReverse → B.X.ExactBloom

theorem realize (Z : Scheme I) {r D ε δ : ℝ} (S : Scale I r D)
    (hD : RoomFor I D) (he : 0 < ε) (hd : 0 < δ) :
    ∃ B : Model I, B.Z = Z ∧ B.r = r ∧ 0 < B.σ ∧ B.σ ≤ ε ∧ B.δ = δ ∧ B.Faithful := by
  obtain ⟨e,p,h⟩ := Hinge.near S.left.pos
  obtain ⟨L,hL,sz,T,μ,g,_,_,_,_,_,_,good⟩ := Z.realize S (lt_min he p) hd
  refine ⟨⟨Z,r,D,hD,S,L.σ,h _ L.sz (le_min_iff.mp hL).2,T.A,T.initial,μ,L.η,δ,g,
    T.start_safe sz,T.finish_safe sz,T.landing⟩,rfl,rfl,L.sz,(le_min_iff.mp hL).1,rfl,good⟩

theorem exists_model (I : SingleCut.Instance n) {ε : ℝ} (he : 0 < ε) :
    ∃ B : Model I, 0 < B.r ∧ B.r < ε ∧ 0 < B.σ ∧ B.σ ≤ ε ∧ B.Faithful := by
  obtain ⟨M,p,q⟩ := Front.devices I he
  obtain ⟨B,_,e,h,k,_,w⟩ := realize M.plan M.scale M.hD he he
  exact ⟨B,e.symm ▸ p,e.symm ▸ q,h,k,w⟩

def chosen (I : SingleCut.Instance n) : Model I := (exists_model I zero_lt_one).choose

theorem chosen_exact (I : SingleCut.Instance n) : (chosen I).Faithful :=
  (exists_model I zero_lt_one).choose_spec.2.2.2.2

theorem iff (h : B.Faithful) (rule) : B.data.Blooms rule ↔ I.canReverse :=
  ⟨B.sound,fun y => B.enough (h y) rule⟩

end Model

namespace Decision
open Bridge Complexity

def possible (rule : Drawing.Rule) (i : NCLWord.Input) : Prop :=
  ∃ B : Model i.2, B.data.Blooms rule

def language (rule : Drawing.Rule) := Source.Wire.recorded (possible rule)

theorem meaning (rule : Drawing.Rule) (i : NCLWord.Input) :
    possible rule i ↔ i.2.canReverse := by
  constructor
  · rintro ⟨B,h⟩
    exact B.sound h
  · intro h
    exact ⟨Model.chosen i.2,((Model.chosen i.2).iff (Model.chosen_exact _) rule).mpr h⟩

theorem table (rule : Drawing.Rule) (I : SingleCut.Instance n) :
    language rule (Source.Wire.wiring I) ↔ I.canReverse :=
  Source.Wire.recorded_iff I _ (meaning rule)

theorem complete (rule : Drawing.Rule) :
    TapeSpace.InPSPACE (language rule) ∧
    (∀ A, TapeSpace.InPSPACE A → PolyRed A (language rule)) :=
  Source.Table.complete _ (meaning rule)

#print axioms complete
#print axioms Model.realize
end Decision
end FreeNet.Distributed.Twelve
