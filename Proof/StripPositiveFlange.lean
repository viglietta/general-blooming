import StripPositiveRail

noncomputable section
namespace PairedInteger.Strip.Topology
open FreeNet.Distributed FreeNet.Distributed.Twelve
open FreeNet.Distributed.Twelve.ShellScale.Schedule (build)
open SaddleMount.EffectivePlane (Plane)
open SaddleMount.ExplicitNormal (dot)
open SaddleMount.Strip (value Weld)
open Socket (head_same interval_mul)
open scoped Classical
set_option maxHeartbeats 400000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 100000
variable {m : ℕ} {J : SingleCut.Instance m} {j : ℕ} {i q : Tile J}

variable (J) (j : ℕ) (b : Blade J)

theorem bladeLink : (build J).link (.inl (owner J b)) (.inr b) :=
  (incidence J (.inr b) (by simp [Scheme.root])).1

def flange := outer J (.inl (owner J b)) (.inr b) (bladeLink J b)
def pivot := inner J (.inl (owner J b)) (.inr b) (bladeLink J b)

theorem flange_read :
    let f := flange J b
    let z := socket J b
    let t := owner J b
    walls J j (.inl t) (back f) = band J j t z.before ∧
    walls J j (.inl t) (step f) = band J j t z.after := by
  intro f z t
  have p : label J (.inl t) f.val = z.p := rfl
  have q : label J (.inl t) (step f).val = z.q := by rw [←next_step];rfl
  have l : label J (.inl t) (back f).val = z.l := by rw [←prev_back];rfl
  have r : label J (.inl t) (step (step f)).val = z.r := by
    rw [←next_step,←next_step];rfl
  have e : Hinge J (.inl t) f.val (.inr b) := (branch (by simp [Scheme.root])).1
  obtain ⟨u,v⟩ := unhinged e
  have a : z.Valid := (socket_spec J b).1
  obtain ⟨_,_,_,_,m,n,x,w,_⟩ := a.entry_sign
  obtain ⟨o,h,g,y,_⟩ := a.exit_sign
  constructor
  · exact band_rail j (back f) (step f) u w (by rw [l];exact n)
      (by rw [step_back,p];exact m) (by rw [q];exact x)
  exact band_rail j (step f) f v y (by rw [q];exact o) (by rw [r];exact h) (by rw [p];exact g)

theorem pivot_read :
    let f := pivot J b
    let i : Tile J := .inr b
    walls J j i (back f) = tipWall J j b (label J i 0) ∧
    walls J j i (step f) = tipWall J j b (label J i 1) := by
  intro f i
  have e : Hinge J i f.val i := (branch (by simp [i,Scheme.root])).2
  have m : 3 ≤ sideCount J i := (sizes J i).1
  have w : f.val = 0 := blade_head J b
  have a : (step f).val = 1 := by rw [step_eq,w,ite_eq_left (show 0+1 < sideCount J i from lt_of_lt_of_le (by decide) m)]
  have h : (back f).val = sideCount J i - 1 := by rw [back_eq,ite_eq_left w]
  obtain ⟨u,v⟩ := unhinged e
  rw [walls,walls,free_read _ u,free_read _ v]
  change bladeWall J j b (back f).val = _ ∧ bladeWall J j b (step f).val = _
  rw [bladeWall,ite_eq_right (by omega : (back f).val ≠ 1),
    ite_eq_left (show (back f).val+1 = sideCount J i by omega),
    bladeWall,ite_eq_left a]
  exact ⟨rfl,rfl⟩

#print axioms flange_read
#print axioms pivot_read
end PairedInteger.Strip.Topology
