import StripTopologySimilar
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


theorem neighboring {i t : Tile J} {k : Fin (sideCount J i)}
    (e : Hinge J i k.val t) (b : Bool) : Free J i (adjacentSide k b).val := by
  cases b
  · change Free J i (back k).val
    intro l z
    have u := separate z
    rw [←step_val,step_back] at u
    exact u t e
  change Free J i (step k).val
  rw [step_val]
  exact separate e

abbrev Transverse (J : SingleCut.Instance m) (j : ℕ) :=
  ∀ i (k : Fin (sideCount J i)), det (foldedPlane J j i)
    (sidePlane J j i (prevId (sideCount J i) k.val)) (sidePlane J j i k.val) ≠ 0

theorem near (a : Transverse J j) (i : Tile J) (k : Fin (sideCount J i)) (b : Bool) :
    det (foldedPlane J j i) (sidePlane J j i k.val)
      (sidePlane J j i (adjacentSide k b).val) ≠ 0 := by
  cases b
  · have u := a i k
    rw [prev_back] at u
    have e (a b c : Plane) : det a b c = -det a c b := by simp [det,dot,cross]; ring
    rw [e]
    exact neg_ne_zero.mpr u
  have u := a i (step k)
  rw [prev_back,back_step] at u
  exact u

theorem matched (d : Bool) (i : Fin (groups J)) (k : Idx J (before d i)) (l : Idx J (some (d,i)))
    (hk : k.val = (sides J (.inl (some (d,i)))).1)
    (hl : l.val = (sides J (.inl (some (d,i)))).2) (b : Bool) :
    ∃ r : ℚ, 0 < r ∧ rimRaw J (.inl (before d i)) (adjacentSide k b).val =
      r • rimRaw J (.inl (some (d,i))) (adjacentSide l (b ^^ true)).val := by
  obtain ⟨p,q⟩ := junction J d i k l hk hl
  cases b
  · exact similar J _ _ k l p
  obtain ⟨r,u,e⟩ := similar J _ _ l k q
  exact ⟨r⁻¹,inv_pos.mpr u, (congrArg (fun z => r⁻¹ • z) e |>.trans
    (inv_smul_smul₀ u.ne' _)).symm⟩

theorem entry (d : Bool) (i : Fin (groups J)) (l : Idx J (some (d,i)))
    (hl : l.val = (sides J (.inl (some (d,i)))).2) (b : Bool) :
    Socket.entryTest J (rimRaw J (.inl (some (d,i))) (adjacentSide l b).val) d i = true := by
  unfold Socket.entryTest
  dsimp only
  rw [←hl,decide_eq_true_eq,mul_eq_zero]
  obtain ⟨p,q,_⟩ := (rim_valid J (.inl (some (d,i))) (adjacentSide l b).isLt).1
  cases b
  · left
    simp only [adjacentSide,Bool.false_eq_true,ite_false] at q
    rw [next_step,step_back] at q
    exact q
  right
  rw [next_mod l.isLt,←step_val]
  exact p

#print axioms entry
#print axioms matched
end PairedInteger.Strip.Topology.Track
end
