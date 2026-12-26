import GateSelect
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

variable {f : X → File}

def atom (u : Triple) := Binary.point (vectorOf u)

theorem atom_injective : Function.Injective atom := by
  intro u v e
  simp only [atom,Binary.point,vectorOf,ExplicitFile.literal_eval,Prod.mk.injEq,Int.cast_inj] at e
  exact Prod.ext e.1 (Prod.ext e.2.1 e.2.2)

def Spot (s : X → Word) (p : X → Point) := ∃ a : X → Triple,
  Computes s (fun x => Binary.encodeVec (vectorOf (a x))) ∧ ∀ x, atom (a x) = p x

def PairedSpot (s : X → Word) (p : X → Point × Point) :=
  Spot s (fun x => (p x).1) ∧ Spot s (fun x => (p x).2)

theorem Spot.lift {p : X → Point} (a : Spot s p) (v : Y → X) (w : Computes t (fun y => s (v y))) :
    Spot t (fun y => p (v y)) := by
  obtain ⟨r,k,g⟩ := a
  exact ⟨_,k.lift v w,fun y => g _⟩

theorem PairedSpot.lift {p : X → Point × Point} (a : PairedSpot s p) (v : Y → X)
    (w : Computes t (fun y => s (v y))) : PairedSpot t (fun y => p (v y)) :=
  ⟨a.1.lift v w,a.2.lift v w⟩

theorem sameSpot : Compare Spot := by
  rintro Y t a b ⟨p,h,r⟩ ⟨q,k,u⟩
  apply (words h k).iff
  intro y
  rw [←r,←u]
  exact ⟨fun e => congrArg Binary.point (Binary.vec_inj e),
    fun e => congrArg _ (congrArg vectorOf (atom_injective e))⟩

theorem samePair : Compare PairedSpot := by
  intro Y t a b u v
  exact ((sameSpot u.1 v.1).both (sameSpot u.2 v.2)).iff fun _ => Prod.ext_iff.symm

theorem Spot.level {p : X → Point} (a : Spot s p) :
    Flag s (fun x => (p x).2.2 = 0) := by
  obtain ⟨u,k,e⟩ := a
  have r : Computes s (fun x => (ExplicitFile.literal (u x).2.2).code) := k.snd.snd
  apply (words r (Computes.const s (ExplicitFile.literal 0).code)).iff
  intro x
  rw [←e]
  change _ ↔ (ExplicitFile.literal (u x).2.2).eval = 0
  rw [ExplicitFile.literal_eval,Int.cast_eq_zero]
  refine ⟨fun h => ?_,fun h => by rw [h]⟩
  have d := congrArg FreeNet.Physical.Formula.eval (FreeNet.Physical.Formula.injective h)
  simpa [ExplicitFile.literal_eval] using d

abbrev Faces (f : File) := Fin (embed f).length
abbrev FileRead (s : X → Word) (f : X → File) := Computes s (fun x => code (f x))

theorem rows (a : FileRead s f) : Count s (fun x => (embed (f x)).length) :=
  (a.map Compile.Indexed.faces_poly).change fun x => (Compile.Indexed.counts (embed (f x))).1

end ContinuousBlooming.Drawings.Integer.Gate
end
