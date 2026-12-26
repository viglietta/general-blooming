import StripTopologySpine
import StripTopologyMatched
noncomputable section
namespace PairedInteger.Strip.Topology.Track
open FreeNet.Distributed FreeNet.Distributed.Twelve
open FreeNet.Distributed.Twelve.ShellScale.Code FreeNet.Distributed.Twelve.ShellScale.Schedule
open SaddleMount.Strip.Source (explicit_scale)
open scoped Classical
set_option maxHeartbeats 320000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 100000
open SaddleMount.EffectivePlane (Plane lift cross det lift_dot)
open SaddleMount.ExplicitNormal (dot dot_scale dot_sub dot_comm)
open SaddleMount.Strip (value)

open SaddleMount.Strip (Weld)
open DividerSpine (before)
variable {m : ℕ} {J : SingleCut.Instance m} {j : ℕ}


theorem joint_band (d : Bool) (i : Fin (groups J)) (k : Idx J (before d i)) (l : Idx J (some (d,i)))
    (hk : k.val = (sides J (.inl (some (d,i)))).1)
    (hl : l.val = (sides J (.inl (some (d,i)))).2)
    (b : Bool) (t : det (stand J j (before d i)) (stand J j (some (d,i)))
      (band J j (before d i) (rimRaw J (.inl (before d i)) (adjacentSide k b).val)) ≠ 0) :
    Weld (stand J j (before d i)) (stand J j (some (d,i)))
      (band J j (before d i) (rimRaw J (.inl (before d i)) (adjacentSide k b).val))
      (band J j (some (d,i)) (rimRaw J (.inl (some (d,i))) (adjacentSide l (b ^^ true)).val)) := by
  obtain ⟨r,p,e⟩ := matched d i k l hk hl b
  rw [e,band_mul J j p] at t ⊢
  exact weld_band J j d i (entry d i l hl _) t

theorem brace (t : Transverse J j) (d : Bool) (i : Fin (groups J))
    (h : (build J).link (.inl (before d i)) (.inl (some (d,i)))) :
    let a : Tile J := .inl (before d i)
    let c : Tile J := .inl (some (d,i))
    Welds (foldedPlane J j a) (foldedPlane J j c) (walls J j a) (walls J j c)
      (outer J a c h) (inner J a c h) := by
  intro a c
  let k := outer J a c h
  let l := inner J a c h
  have u : Hinge J a k.val c := ⟨(parent_iff.mp h).1,.inl ⟨(parent_iff.mp h).2,rfl⟩⟩
  have v : Hinge J c l.val c := ⟨(parent_iff.mp h).1,.inr ⟨rfl,rfl⟩⟩
  refine ⟨true,fun b => ?_⟩
  have p := neighboring (k:=k) u b
  have q := neighboring (k:=l) v (b ^^ true)
  have r := near t a k b
  have y : sidePlane J j a k.val = foldedPlane J j c := (paired_read j h).1
  rw [y,free_read j p] at r
  change Weld (foldedPlane J j a) (foldedPlane J j c)
    (sidePlane J j a (adjacentSide k b).val) (sidePlane J j c (adjacentSide l (b ^^ true)).val)
  rw [free_read j p,free_read j q]
  exact joint_band (J:=J) (j:=j) d i k l rfl rfl b r

theorem spine_weld (t : Transverse J j) (a : Tile J) (r : DividerTree.Support (groups J))
    (h : (build J).link a (.inl r)) :
    Welds (foldedPlane J j a) (foldedPlane J j (.inl r)) (walls J j a) (walls J j (.inl r))
      (outer J a (.inl r) h) (inner J a (.inl r) h) := by
  obtain ⟨n,u⟩ := parent_iff.mp h
  subst a
  rcases r with _|⟨d,i⟩
  · exact False.elim (n rfl)
  exact brace t d i h

#print axioms spine_weld
end PairedInteger.Strip.Topology.Track
end
