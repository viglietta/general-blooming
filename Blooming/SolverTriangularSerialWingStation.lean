import SolverTriangularSerialWingProfile

noncomputable section
namespace TriangleTree.Comparisons.Wing
open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open FreeNet.Distributed.Twelve.ShellScale.Code
open Complexity Bridge.Emit
open FiniteDrawing.Compile.Serial (Computes)
open scoped Classical
set_option maxHeartbeats 550000
set_option synthInstance.maxSize 512

open Pattern Bridge
open Serial (Listed Layout labels list code nodup total Reads Policy)
variable {Ω : Type} {s : Ω → Word} {n : Ω → ℕ} {I : ∀ x, SingleCut.Instance (n x)}

open TriangleTree.Crossing

private theorem first_profile (b : Box) (d : ℝ) :
    (if b = none then Profile.wide d else Profile.band (sndBand b) (fstBand b)) =
      (Profile.profiles d b).1 := by
  rcases b with _ | ⟨p,q⟩ <;> simp [Profile.profiles,sndBand,fstBand]

private theorem second_profile (b : Box) (d : ℝ) :
    (if b = none then Profile.wide d else Profile.band (fstBand b) (sndBand b)) =
      (Profile.profiles d b).2 := by
  rcases b with _ | ⟨p,q⟩ <;> simp [Profile.profiles,sndBand,fstBand]

theorem profiles_read (h : Computes s (fun x => NCLWord.encode (I x)))
    (ord : ∀ x, Policy (I x)) {i : ∀ x, A (I x)} {j : ∀ x, B (I x)}
    (u : Computes s (fun x => code (i x))) (v : Computes s (fun x => code (j x)))
    {d : Ω → ℝ} (a : Scalar s d) :
    ProfileData s (fun x => (Profile.station (d x) (i x) (j x)).1) ∧
    ProfileData s (fun x => (Profile.station (d x) (i x) (j x)).2) := by
  have w := Serial.cells h ord (l:=i) (k:=j) u v
  have c : Flag s (fun x => entry (I x) (i x) (j x) = none) :=
    w (fun z => [@decide (z = none) (Classical.propDecidable _)])
  have p := w.map fstBand
  have q := w.map sndBand
  obtain ⟨l,r⟩ := Serial.fstEndpoints (I:=I) (l:=i) (k:=j) w
  obtain ⟨z,t⟩ := Serial.sndEndpoints (I:=I) (l:=i) (k:=j) w
  have main := ProfileData.wide a
  exact ⟨(ProfileData.branch c main (ProfileData.band q p z t)).change
      (fun x => first_profile (entry (I x) (i x) (j x)) (d x)),
    (ProfileData.branch c main (ProfileData.band p q l r)).change
      (fun x => second_profile (entry (I x) (i x) (j x)) (d x))⟩

#print axioms profiles_read

end TriangleTree.Comparisons.Wing
