import WeldRigid
import WeldContactsCost
import WeldValid
import SolverRelayMembership

noncomputable section
namespace Welded
open SaddleShell FiniteDrawing FiniteDrawing.Occurrence FiniteDrawing.Compile
open ContinuousBlooming.Drawings.Integer
open Complexity Bridge.Workspace Bridge.TapeSpace
open ConvexUnfolding.SectionE.RegisteredPairMaps
open Bridge.GateInit
open scoped Classical
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 512

def constraints (r : ContactPolicy) (b : Bool) (f : File) : QF (Vars f) :=
  .both ((file (embed f)).space r b) (.both (rigidFormula f) (clearFormula f))

theorem read_iff (r : ContactPolicy) (b : Bool) (f : File) (z : Vars f → ℝ) :
    Compile.holds (Poly.ev z) (constraints r b f) ↔
    z = lift (embed f) ((file (embed f)).read z) ∧
      (file (embed f)).read z ∈ region f r b := by
  rw [constraints,Compile.both_ok, Chart.space_iff _ (file_valid _),Compile.both_ok]
  rw [and_assoc]
  apply and_congr_right
  intro h
  have a := rigid_ok f ((file (embed f)).read z)
  have c := clear_ok f ((file (embed f)).read z)
  rw [←h] at a c
  rw [a,c]
  rfl

theorem path_read (r : ContactPolicy) (b : Bool) (f : File) :
    JoinedIn {z | Compile.holds (Poly.ev z) (constraints r b f)}
      (lift (embed f) (start (embed f))) (lift (embed f) (finish (embed f))) ↔
    possible f r b := by
  rw [←path_iff]
  constructor
  · intro p
    have k := p.map (read_cont (embed f)).continuousOn
    rw [recover,recover] at k
    apply k.mono
    rintro _ ⟨z,hz,rfl⟩
    exact ((read_iff r b f z).mp hz).2
  intro p
  apply (p.map (lift_cont (embed f)).continuousOn).mono
  rintro _ ⟨y,hy,rfl⟩
  apply (read_iff r b f _).mpr
  rw [recover]
  exact ⟨rfl,hy⟩

theorem join_cost {u v : File → Word} (hu : Space code u) (hv : Space code v) :
    Space code (fun f => Serial.two 4 (u f) (v f)) := by
  apply ((hu.pair hv).map (Serial.two_poly 4 firstWord_polyTime secondWord_polyTime)).change
  intro x
  rw [firstWord_pair,secondWord_pair]

theorem cost : SeamCost := by
  intro X s f i j
  exact seam_cost (s:=s) (f:=f) (i:=i) (j:=j)

theorem constraints_cost (r : ContactPolicy) (b : Bool) :
    Space code (fun f => (emitFormula (node f) (constraints r b f)).toData.toBits) := by
  have both := join_cost (Space.fast (rigid_cost cost)) (Space.fast (clear_cost cost))
  have first : Space code (fun f => Serial.form (node f) ((file (embed f)).space r b)) :=
    (fileFormula_space r b).pull embed
  apply (join_cost first both).change
  intro f
  rw [Serial.both,Serial.both]
  rfl

theorem motion_space (r : ContactPolicy) (b : Bool) :
    Space code (fun f => [decide (possible f r b)]) := by
  have ans := FiniteZero.ContactRadius.paths
    (s:=code) (n:=fun f => dimension (embed f))
    (f:=fun f => emitFormula (node f) (constraints r b f))
    (u:=fun f => sceneStart r b (embed f)) (v:=fun f => sceneGoal r b (embed f))
    ((fileDimension_space r b).pull embed) (constraints_cost r b)
    ((fileSource_space r b).pull embed) ((fileTarget_space r b).pull embed)
    (fun f => emitFormula_arity _ _) (fun f => (scene_endpoints r b (embed f)).1)
    (fun f => (scene_endpoints r b (embed f)).2)
  apply ans.change
  intro f
  simp only [List.cons.injEq,and_true]
  rw [Bool.eq_iff_iff,decide_eq_true_eq,decide_eq_true_eq]
  exact (emitJoined (node f) (constraints r b f)
    (lift (embed f) (start (embed f))) (lift (embed f) (finish (embed f)))).trans
      (path_read r b f)

theorem motion_language (r : ContactPolicy) (b : Bool) :
    InPSPACE (fun w => ∃ g : File, code g = w ∧ possible g r b) := by
  apply guarded (fun w => (check w).headD false) (Bridge.Emit.head_poly check_poly)
    check_spec (motion_space r b) _ _ (fun _ => ⟨_,rfl⟩)
  intro w
  simp only [List.cons.injEq,and_true,decide_eq_true_eq]

theorem upper (r : ContactPolicy) (b : Bool) : InPSPACE (problem r b) :=
  validated r b (motion_language r b)

#print axioms upper
end Welded
end
