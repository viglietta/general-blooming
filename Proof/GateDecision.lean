import GateLinkTest
import GateProblem
import ConvexUnfolding.Machines.RegisteredBitDecision
noncomputable section
namespace ContinuousBlooming.Drawings.Integer.Gate
open SaddleShell FiniteDrawing
open scoped Classical
set_option maxHeartbeats 500000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 100000
open Complexity
open Bridge.Emit (ones)
open FreeNet.Distributed.Twelve.ShellScale.Code (Flag Count)
open FiniteDrawing.Compile.Serial (Computes)
open Triangles (solid)
variable {X Y : Type} {s : X → Word} {t : Y → Word} {n : X → ℕ}

open Bridge.GateInit (bool_poly cond_poly const_poly)
open ConvexUnfolding.SectionF.RegisteredBitDecision (inP_of_bit)
open Bridge.TapeSpace (InPSPACE of_reduction)

theorem code_injective : Function.Injective code := by
  have d : Function.Injective entry := by
    intro p q e
    exact Prod.ext (atom_injective (congrArg (fun v => (Binary.coords v).1) e))
      (atom_injective (congrArg (fun v => (Binary.coords v).2) e))
  intro a b e
  exact List.map_injective_iff.mpr (List.map_injective_iff.mpr d) (Binary.injective e)

theorem on_file (m : Model) (f : File) : accepted m (code f) ↔ Legal m f := by
  constructor
  · rintro ⟨g,e,h⟩
    exact code_injective e ▸ h
  exact fun h => ⟨f,rfl,h⟩

theorem check_motion (m : Model) (r : ContactPolicy) (b : Bool) (w : Word) :
    problem m r b w ↔ accepted m w ∧ language r b w := by
  constructor
  · rintro ⟨f,e,h,c⟩
    exact ⟨⟨f,e,h⟩,f,e,c⟩
  rintro ⟨⟨f,rfl,v⟩,g,e,h⟩
  obtain rfl := code_injective e
  exact ⟨_,rfl,v,h⟩

theorem on_valid {m : Model} {f : File} (h : Legal m f) (r : ContactPolicy) (b : Bool) :
    problem m r b (code f) ↔ language r b (code f) :=
  (check_motion _ _ _ _).trans (and_iff_right ((on_file m f).mpr h))

def LocalTest : Prop := Flag code (fun f => Surface (solid f))

theorem decideLegal {f : X → File} (m : Model) (h : FileRead s f)
    (g : Flag s (fun x => Surface (solid (f x)))) : Flag s (fun x => Legal m (f x)) :=
  ((rowsTest m h).both (g.both ((sphereTest h).both ((linksTest h).both (netTest h))))).iff fun _ =>
    ⟨fun e => ⟨e.1,e.2.1,e.2.2.1,e.2.2.2.1,e.2.2.2.2⟩,
      fun e => ⟨e.listed,e.faces,e.closed,e.links,e.net⟩⟩

theorem verifier (g : LocalTest) (m : Model) : ∃ p : Word → Word, PolyTime p ∧
    ∀ w, accepted m w ↔ (p w).headD false = true := by
  obtain ⟨v,a,e⟩ := (decideLegal (s:=code) (f:=id) m (Computes.source code) g).run
  refine ⟨_,bool_poly (· && ·) check_poly a,fun w => ?_⟩
  simp only [List.headD_cons,Bool.and_eq_true]
  rw [check_spec w]
  constructor
  · rintro ⟨f,rfl,h⟩
    exact ⟨⟨_,rfl⟩,by rw [e]; simpa using h⟩
  rintro ⟨⟨f,rfl⟩,u⟩
  rw [e] at u
  exact ⟨f,rfl,by simpa using u⟩

theorem validated (g : LocalTest) (m : Model) :
    InP (accepted m) ∧ ∀ r b, InPSPACE (problem m r b) := by
  obtain ⟨p,h,v⟩ := verifier g m
  refine ⟨inP_of_bit p h _ v,fun r b => of_reduction (membership r b) ?_⟩
  refine ⟨_,cond_poly h polyTime_id (const_poly [true]),fun w => ?_⟩
  have a : ¬language r b [true] := fun k => reject r b ((syntax_iff _ r b).mp k).2
  rw [check_motion,v]
  split <;> simp_all

#print axioms validated
end ContinuousBlooming.Drawings.Integer.Gate
end
