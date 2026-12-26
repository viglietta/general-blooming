import SolverShellShiftBoard

noncomputable section
namespace FreeNet.Distributed.Twelve.ShellScale.Code
open Complexity Bridge
open SaddleShell SaddleShell.DividerMotion
open scoped Classical
set_option maxHeartbeats 250000
set_option synthInstance.maxSize 512

theorem source_packet (A : Language) (h : TapeSpace.InPSPACE A) :
    ∃ i : Word → NCLWord.Input,
      PolyTime (fun w => Source.Wire.wiring (i w).2) ∧
      PolyTime (fun w => packet chosenKey (Source.Wire.wiring (i w).2)) ∧
      ∀ w, ∀ Z : Scheme (i w).2, ∃ B : Model (i w).2,
        B.Z = Z ∧ Matches (Source.Wire.wiring (i w).2) B ∧
        B.X.ClosedGeometry ∧ B.X.snapshot = B.staticInput ∧
        Fintype.card B.X.layout.Face ≤ 700 * (Source.Wire.wiring (i w).2).length + 30030 ∧
        Nonempty (B.data.Attempt first last) ∧
        (A w → B.X.ExactBloom) ∧
        (¬ A w → ∀ M : B.data.Attempt first last, M.collision) ∧
        ∀ rule, A w ↔ B.staticInput.data.Blooms rule := by
  obtain ⟨i,time,ok⟩ := TwoRows.signed_hard A h
  have t := Source.Wire.output_poly (i:=i) time
  refine ⟨i,t,polyTime_comp (g:=packet chosenKey) (packet_cost chosen_cost) t,?_⟩
  intro w Z
  obtain ⟨B,z,m,f,e⟩ := fixed_packet Z
  exact ⟨B,z,m,B.geometry,B.canonical,B.size_bound,⟨B.trial⟩,
    fun a => f ((ok w).mp a),fun a => B.forced (mt (ok w).mpr a),
    fun rule => (ok w).trans (e rule).symm⟩

#print axioms source_packet
end FreeNet.Distributed.Twelve.ShellScale.Code
