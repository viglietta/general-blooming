import SolverBandFlexibleSearch
import SolverBandValidSpace

namespace Bridge.Workspace.Param.Address
open Complexity FiniteDrawing.FiniteZero Thom Sweep Flexible
open SourceSpace (Bits)
noncomputable section

variable {r : Query} (d : SweepData r)

abbrev Tracks := Vertices d BandChoice.point
abbrev number := encode d BandChoice.point BandChoice.point_mem

def BandOK (v : ℕ) :=
  ValidBand d.D d.q (lowField r.n d.N d.D v) (highField r.n d.N d.D v)

def digit (v : ℕ) : Fin (tagBound r.n d.N) :=
  ⟨tagField r.n d.N v,Nat.mod_lt _ (tagBound_pos _ _)⟩

def LiveAt (v : ℕ) (a : BandOK d v) :=
  digit d v ∈ usedTags r.P r.h d.M d.N d.g (BandChoice.point (ValidBand.span a))

def Active (v : ℕ) := 2 ≤ v ∧ ∃ a : BandOK d v, LiveAt d v a

theorem reconstruct (n N D v : ℕ) (le : 2 ≤ v) :
    (lowField n N D v * SignHash.width D + highField n N D v) *
      tagBound n N + tagField n N v + 2 = v := by
  unfold lowField highField tagField
  rw [Nat.mul_comm (_ / _) _,Nat.div_add_mod,Nat.mul_comm (_ / _) _,Nat.div_add_mod,Nat.sub_add_cancel le]

theorem two (b : Span d.q) (j : usedTags r.P r.h d.M d.N d.g (BandChoice.point b)) :
    2 ≤ Controller.value (number d (.inr ⟨b,j⟩)).val := by
  let i : Tracks d := .inr ⟨b,j⟩
  let k := nodeCode d.D (shift BandChoice.point BandChoice.point_mem d.atlas r.compact i)
  have eq : Controller.value (number d i).val = k.val :=
    Controller.value_field _ _ (k.isLt.trans_le d.fits)
  exact eq.symm ▸ (show 2 ≤ k.val from Nat.le_add_left _ _)

theorem active_iff (v : ℕ) :
    Active d v ↔ ∃ b j, Controller.value (number d (.inr ⟨b,j⟩)).val = v := by
  constructor
  · rintro ⟨le,a,live⟩
    let b := ValidBand.span a
    let j : usedTags r.P r.h d.M d.N d.g (BandChoice.point b) := ⟨digit d v,live⟩
    let w := Controller.value (number d (.inr ⟨b,j⟩)).val
    have p := encode_fields d BandChoice.point BandChoice.point_mem b j
    have low : lowField r.n d.N d.D w = lowField r.n d.N d.D v :=
      p.1.trans (ValidBand.fields a).1
    have high : highField r.n d.N d.D w = highField r.n d.N d.D v :=
      p.2.1.trans (ValidBand.fields a).2
    have tag : tagField r.n d.N w = tagField r.n d.N v := p.2.2
    refine ⟨b,j,?_⟩
    have h := reconstruct r.n d.N d.D w (two d b j)
    rw [low,high,tag,reconstruct _ _ _ _ le] at h
    exact h.symm
  · rintro ⟨b,j,rfl⟩
    have p := encode_fields d BandChoice.point BandChoice.point_mem b j
    let v := Controller.value (number d (.inr ⟨b,j⟩)).val
    have a : BandOK d v := ⟨b,p.1.symm,p.2.1.symm⟩
    refine ⟨two d b j,a,?_⟩
    unfold LiveAt
    rw [show digit d v = j.val from Fin.ext p.2.2]
    rw [ValidBand.unique a d.atlas.nonzero d.le p.1.symm p.2.1.symm]
    exact j.property

theorem track_iff (i : Bits d.w) :
    Active d (Controller.value i.val) ↔ ∃ b j, number d (.inr ⟨b,j⟩) = i := by
  rw [active_iff]
  refine exists_congr fun b => exists_congr fun j => ?_
  exact ⟨fun h => (FiniteDrawing.Signs.wordEquiv _).symm.injective (Fin.ext h),
    fun h => congrArg (fun a => Controller.value a.val) h⟩

#print axioms track_iff
end
end Bridge.Workspace.Param.Address
