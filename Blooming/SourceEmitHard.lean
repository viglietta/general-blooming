import SourceEmitMeaning
import Bridge.SourceHardness

namespace FreeNet.Source.Wire
open Complexity Bridge Relation
variable {n m : Nat} (I : SingleCut.Instance n)
noncomputable section
open Classical

def extend (x : Marked.Edges I → Bool) : Assignment := fun w =>
  decide (∀ e, edgeKey I e = w → x e = true)

theorem at_key (x : Marked.Edges I → Bool) (e : Marked.Edges I) :
    extend I x (edgeKey I e) = x e := by
  have h (a b : Marked.Edges I) : edgeKey I a = edgeKey I b ↔ a = b :=
    (edgeKey_inj I).eq_iff
  simp [extend,h]

theorem view_extend (x : Marked.Edges I → Bool) : view I (extend I x) = x :=
  funext (at_key I x)

theorem extend_done : extend I (fun _ => true) = (fun _ => true) := by
  funext w
  simp [extend]

theorem allowed (x : Marked.Edges I → Bool) :
    legal (wiring I) (extend I x) ↔ (Marked.net I).legal x := by
  rw [legal_spec,view_extend]

theorem extend_flip {x y : Marked.Edges I → Bool} (h : Flip (Marked.net I).legal x y) :
    Flip (legal (wiring I)) (extend I x) (extend I y) := by
  obtain ⟨a,b,i,ne,eq⟩ := h
  refine ⟨(allowed I x).mpr a,(allowed I y).mpr b,edgeKey I i,?_,?_⟩
  · rwa [at_key,at_key]
  · intro w nw
    unfold extend
    have key (e : Marked.Edges I) (he : edgeKey I e = w) : x e = y e := by
      exact eq e (fun e' => nw (he.symm.trans (congrArg _ e')))
    have k : (∀ e, edgeKey I e = w → x e = true) ↔ (∀ e, edgeKey I e = w → y e = true) :=
      forall_congr' (fun e => forall_congr' (fun he => by rw [key e he]))
    exact decide_eq_decide.mpr k

theorem extend_path {x y : Marked.Edges I → Bool}
    (h : ReflTransGen (Flip (Marked.net I).legal) x y) :
    ReflTransGen (Flip (legal (wiring I))) (extend I x) (extend I y) := by
  induction h with
  | refl => exact .refl
  | tail _ e ih => exact .tail ih (extend_flip I e)

theorem view_flip {x y : Assignment} (h : Flip (legal (wiring I)) x y) :
    ReflTransGen (Flip (Marked.net I).legal) (view I x) (view I y) := by
  obtain ⟨a,b,w,ne,eq⟩ := h
  by_cases hw : ∃ e, edgeKey I e = w
  · obtain ⟨e,rfl⟩ := hw
    exact .single ⟨(legal_spec I x).mp a,(legal_spec I y).mp b,e,ne,
      fun j h => eq _ (fun he => h (edgeKey_inj I he))⟩
  have same : view I x = view I y := funext (fun e => eq _ (fun he => hw ⟨e,he⟩))
  rw [same]

theorem view_path {x y : Assignment} (h : ReflTransGen (Flip (legal (wiring I))) x y) :
    ReflTransGen (Flip (Marked.net I).legal) (view I x) (view I y) := by
  induction h with
  | refl => exact .refl
  | tail _ e ih => exact ih.trans (view_flip I e)

theorem table_iff : tableReach (wiring I) ↔ I.canReverse := by
  rw [← Marked.reach_iff]
  constructor
  · rintro ⟨x,hx,p⟩
    rw [← (starts_spec I x).mp hx]
    exact view_path I p
  · intro p
    refine ⟨extend I (Marked.start I),(starts_spec I _).mpr (view_extend I _),?_⟩
    simpa only [extend_done] using extend_path I p

theorem wiring_congr (J : SingleCut.Instance m) (h : wiring I = wiring J) :
    I.canReverse ↔ J.canReverse := by
  rw [←table_iff,←table_iff,h]

theorem output_poly {i : Word → NCLWord.Input}
    (hi : PolyTime (fun w => NCLWord.encode (i w).2)) :
    PolyTime (fun w => wiring (i w).2) :=
  polyTime_congr (fun w => writer_spec (i w).2) (polyTime_comp (g:=writer) writer_poly hi)

theorem hard (A : Language) (h : TapeSpace.InPSPACE A) : PolyRed A tableReach := by
  obtain ⟨i,time,ok⟩ := TwoRows.signed_hard A h
  exact ⟨_,output_poly (i:=i) time,fun w => (ok w).trans (table_iff _).symm⟩

def recorded (P : NCLWord.Input → Prop) : Language := fun w =>
  ∃ i, wiring i.2 = w ∧ P i

theorem recorded_iff (P : NCLWord.Input → Prop) (ok : ∀ i, P i ↔ i.2.canReverse) :
    recorded P (wiring I) ↔ I.canReverse := by
  constructor
  · rintro ⟨i,h,p⟩
    exact (wiring_congr i.2 I h).mp ((ok i).mp p)
  · intro h
    exact ⟨⟨_,I⟩,rfl,(ok ⟨_,I⟩).mpr h⟩

theorem recorded_hard (P : NCLWord.Input → Prop) (ok : ∀ i, P i ↔ i.2.canReverse)
    (A : Language) (h : TapeSpace.InPSPACE A) : PolyRed A (recorded P) := by
  obtain ⟨i,time,he⟩ := TwoRows.signed_hard A h
  exact ⟨_,output_poly (i:=i) time,fun w => (he w).trans (recorded_iff _ P ok).symm⟩

end
end FreeNet.Source.Wire

#print axioms FreeNet.Source.Wire.writer_poly
#print axioms FreeNet.Source.Wire.writer_spec
#print axioms FreeNet.Source.Wire.table_iff
#print axioms FreeNet.Source.Wire.hard
#print axioms FreeNet.Source.Wire.recorded_hard
