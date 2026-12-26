import SolverAddress

namespace Bridge.Workspace.Param.Address
open Complexity FiniteDrawing.FiniteZero Thom Sweep Flexible
open SourceSpace (Bits)
open scoped Classical
noncomputable section

variable {r : Query} (d : SweepData r)

def selected (v : ℕ) (h : Active d v) : Tracks d :=
  .inr ⟨ValidBand.span (Classical.choose h.2),⟨digit d v,Classical.choose_spec h.2⟩⟩

def recover (v : ℕ) : Tracks d :=
  if h : Active d v then selected d v h else if v = 1 then .inl true else .inl false

def usable (v : ℕ) := v ≤ 1 ∨ Active d v

theorem selected_val (v : ℕ) (h : Active d v) :
    Controller.value (number d (selected d v h)).val = v := by
  let a := Classical.choose h.2
  let b := ValidBand.span a
  let j : usedTags r.P r.h d.M d.N d.g (BandChoice.point b) := ⟨digit d v,Classical.choose_spec h.2⟩
  let w := Controller.value (number d (.inr ⟨b,j⟩)).val
  have p := encode_fields d BandChoice.point BandChoice.point_mem b j
  have low : lowField r.n d.N d.D w = lowField r.n d.N d.D v :=
    p.1.trans (ValidBand.fields a).1
  have high : highField r.n d.N d.D w = highField r.n d.N d.D v :=
    p.2.1.trans (ValidBand.fields a).2
  have tag : tagField r.n d.N w = tagField r.n d.N v := p.2.2
  have e := reconstruct r.n d.N d.D w (two d b j)
  rw [low,high,tag,reconstruct _ _ _ _ h.1] at e
  exact e.symm

theorem initial (b : Bool) :
    Controller.value (number d (.inl b)).val = b.toNat := by
  let j := nodeCode d.D (shift BandChoice.point BandChoice.point_mem d.atlas r.compact (.inl b))
  have eq : Controller.value (number d (.inl b)).val = j.val :=
    Controller.value_field _ _ (j.isLt.trans_le d.fits)
  rw [eq]
  cases b <;> rfl

theorem recovered (i : Bits d.w) (h : usable d (Controller.value i.val)) :
    number d (recover d (Controller.value i.val)) = i := by
  apply (FiniteDrawing.Signs.wordEquiv _).symm.injective
  apply Fin.ext
  let v := Controller.value i.val
  change Controller.value (number d (recover d v)).val = v
  unfold recover
  split
  · rename_i yes
    exact selected_val d v yes
  · rename_i bad
    have le : v ≤ 1 := Or.resolve_right h bad
    split
    · rw [initial]; exact Eq.symm (by assumption : v = 1)
    · rw [initial]; change 0 = v; omega

theorem available (i : Tracks d) : usable d (Controller.value (number d i).val) := by
  rcases i with b|⟨b,j⟩
  · exact Or.inl ((initial d b).trans_le b.toNat_le)
  · exact Or.inr ((active_iff d _).mpr ⟨b,j,rfl⟩)

def trace (v : ℕ) :=
  node BandChoice.point BandChoice.point_mem d.atlas r.compact r.start r.goal (recover d v)

theorem adjacent_iff (i j : Bits d.w) :
    d.adjacent i j ↔ usable d (Controller.value i.val) ∧ usable d (Controller.value j.val) ∧
      Track.Meet (trace d (Controller.value i.val)) (trace d (Controller.value j.val)) := by
  rw [← unchanged d BandChoice.point BandChoice.point_mem]
  constructor
  · rintro ⟨x,y,rfl,rfl,meet⟩
    have e (a : Tracks d) : recover d (Controller.value (number d a).val) = a :=
      encode_injective d BandChoice.point BandChoice.point_mem
        (recovered d _ (available d a))
    refine ⟨available d x,available d y,?_⟩
    unfold trace
    simp only [number] at e
    rw [e x,e y]
    exact meet
  · rintro ⟨a,b,e⟩
    exact ⟨_,_,recovered d i a,recovered d j b,e⟩

#print axioms adjacent_iff
end
end Bridge.Workspace.Param.Address
