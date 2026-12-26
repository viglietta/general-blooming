import ForkRelay
import SourceMarked

noncomputable section
namespace FreeNet.Distributed
open Source Source.Marked Relation

variable {n : ℕ} (I : SingleCut.Instance n)

def switch : Edges I := .inl (.inr true)

theorem switch_positive {b : Edges I → Bool}
    (h : ReflTransGen (Flip (net I).legal) (start I) b) (hb : b (switch I) = true) :
    I.canReverse := by
  let endBits := encode (table I) I.final
  let v := orient endBits b
  have eq : orient endBits v = b := orient_involutive _ _
  have h₀ : Source.Path (machine (table I)).legal (encode (table I) I.initial) v := by
    apply (directed_path _ endBits _ _).mp
    rw [eq]
    exact (path_iff _ _).mp h
  have he := read_path (table I) h₀
  rw [row_spec] at he
  change Source.Path (SingleCut.Marked.models (SingleCut.Marked.gate
    (SingleCut.Marked.formula I.nodes) (I.marked,!(I.start I.marked)))) I.initial (data v) at he
  rw [SingleCut.Marked.models_gate,SingleCut.Marked.models_formula] at he
  have vs : data v (.inr true) = true := hb
  obtain ⟨y,hy,eqy⟩ := SingleCut.Marked.first_switch he rfl vs
  refine ⟨y,hy,?_⟩
  change y I.marked = !(I.start I.marked) at eqy
  cases e : I.start I.marked <;> simp [e] at eqy ⊢ <;> exact eqy

def key : ForkRelay.Edge (net I) :=
  .inl ⟨switch I,ForkRelay.middle (net I) (switch I)⟩

theorem key_reach {b : ForkRelay.Edge (net I) → Bool}
    (h : ReflTransGen (Flip (ForkRelay.net (net I)).legal) (ForkRelay.copy (net I) (start I)) b)
    (hb : b (key I) = true) : I.canReverse :=
  switch_positive I (ForkRelay.project_reach (net I) h) hb

theorem key_complete {b : ForkRelay.Edge (net I) → Bool}
    (h : ReflTransGen (Flip (ForkRelay.net (net I)).legal) (ForkRelay.copy (net I) (start I)) b)
    (hb : b (key I) = true) : ReflTransGen (Flip (ForkRelay.net (net I)).legal)
      (ForkRelay.copy (net I) (start I)) (fun _ => true) :=
  (ForkRelay.reach_iff (net I) _ (fun _ => true)).mpr ((Marked.reach_iff I).mpr (key_reach I h hb))

#print axioms key_complete
end FreeNet.Distributed
