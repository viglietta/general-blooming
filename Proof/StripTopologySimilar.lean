import StripTopologyProportion
noncomputable section
namespace PairedInteger.Strip.Topology.Track
open FreeNet.Distributed FreeNet.Distributed.Twelve
open FreeNet.Distributed.Twelve.ShellScale.Code FreeNet.Distributed.Twelve.ShellScale.Schedule
open SaddleMount.Strip.Source (explicit_scale)
open DividerSpine SaddlePolygon SaddlePolygon.Boundary
open scoped Classical
set_option maxHeartbeats 320000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 100000

open SaddleMount.EffectivePlane (Plane lift cross det lift_dot)
open SaddleMount.ExplicitNormal (dot dot_scale dot_sub dot_comm)
open SaddleMount.Strip (value)

variable {m : ℕ} (J : SingleCut.Instance m) (i t : DividerTree.Support (groups J))
abbrev Idx (J : SingleCut.Instance m) (i : DividerTree.Support (groups J)) :=
  Fin (sideCount J (.inl i))
def carrier := (build J).baseSheet (explicit_scale J) none

theorem located (k : ℕ) :
    lift (PairedInteger.Strip.label J (.inl i) k) =
      (carrier J).world ((view J (.inl i)).atNum k) := by
  exact (label_spec J (.inl i) k).trans
    ((build J).world_eq (explicit_scale J) (initial J) (.inl none) _).symm

theorem lift_inj : Function.Injective lift := by
  rintro ⟨x,y,z⟩ ⟨x',y',z'⟩ h
  simpa only [lift,Prod.mk.injEq,Rat.cast_inj] using h

theorem same_label {k l : ℕ} (h : (view J (.inl i)).atNum k = (view J (.inl t)).atNum l) :
    PairedInteger.Strip.label J (.inl i) k = PairedInteger.Strip.label J (.inl t) l := by
  have u := (located J i k).trans ((congrArg (carrier J).world h).trans (located J t l).symm)
  exact lift_inj u

theorem marks {d : ℕ} (hd : 3 ≤ d) (k : Fin d) :
    (back k).val ≠ k.val ∧ (back k).val ≠ (step k).val ∧ k.val ≠ (step k).val ∧
    k.val ≠ (step (step k)).val ∧ (step k).val ≠ (step (step k)).val := by
  simp only [step_eq,back_eq]
  split_ifs <;> omega

attribute [local irreducible] view View.atNum PairedInteger.Strip.label

theorem similar (k : Idx J i) (l : Idx J t)
    (h : Surround (view J (.inl i)) (view J (.inl t)) k l) :
    ∃ r : ℚ, 0 < r ∧ rimRaw J (.inl i) (back k).val = r • rimRaw J (.inl t) (step l).val := by
  obtain ⟨a,b,c,_⟩ := marks (sizes J (.inl i)).1 k
  obtain ⟨_,_,e,f,g⟩ := marks (sizes J (.inl t)).1 l
  obtain ⟨⟨u,v,w⟩,x,_⟩ := rim_valid J (.inl i) (back k).isLt
  obtain ⟨⟨r,s,d⟩,y,_⟩ := rim_valid J (.inl t) (step l).isLt
  rw [next_step,step_back] at v
  rw [next_step] at s
  have j := same_label J i t h.1
  have z := same_label J i t h.2.1
  have aa := num_turn (view J (.inl i)) (back k).isLt k.isLt (step k).isLt a b c
  have bb := base_turn J t (step l).isLt (step (step l)).isLt l.isLt g e.symm f.symm
  have t₁ := line (located J i _) (located J i _) (located J i _) aa h.2.2
    (located J t _) u v
  have t₂ := w _ (step k).isLt b (by rw [next_step,step_back];exact c)
  rw [j] at v
  erw [z] at t₂
  exact positive bb r s (d _ l.isLt e.symm (by rw [next_step];exact f.symm)) y v t₁ t₂ x

#print axioms similar
end PairedInteger.Strip.Topology.Track
end
